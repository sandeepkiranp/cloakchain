//! `--e2e`: the complete flow over a real Monero chain.
//!
//! Same chain as `--prove`, restricted to 1-input/1-output spends (build with
//! `--features single-output`): genesis mints 100 to Alice, Alice pays Bob 100,
//! Bob pays Carol 100. Instead of appending each entry to the history directly,
//! every entry travels through the public transport:
//!
//! 1. the hidden wallet writes it as a DataHide job (`Y`, `rho`, `payload`) into
//!    the sending party's `<work>/<party>/cloak/outbox/`;
//! 2. the harness makes ordinary transfers from that party's `monero-wallet-rpc`
//!    (started with `--cloak-dir <work>/<party>/cloak`), which embeds the job in
//!    the free CLSAG responses, until the job's root is committed;
//! 3. the recipient's `cloakchain-scan` recovers the payload from the chain;
//! 4. only the recovered bytes are parsed, appended to the history and accepted.
//!
//! On regtest (`--regtest`) the harness mines blocks itself; otherwise it waits
//! for the network. Payload = `BoardEntry::to_bytes()` unchanged; `rho` = the
//! low 32 bytes of the entry's serial number, output commitment and tag, carried
//! but not checked (the hidden wallet checks the payload itself).
//!
//! Every party's history is the one replayed from the recovered entries, in
//! chain order. This harness recovers each entry with its recipient's key and
//! shares the replay, since all entries here are its own.

use super::*;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

pub struct Config {
    pub work: PathBuf,
    pub scan_bin: PathBuf,
    /// host:port of monerod's RPC
    pub daemon: String,
    /// party name -> host:port of its monero-wallet-rpc
    pub wallets: Vec<(String, String)>,
    pub regtest: bool,
    /// atomic units sent (to itself) by each carrier transfer
    pub carrier_amount: u64,
    /// how carriers are made: `transfer` (the wallet picks inputs; it prefers
    /// two) or `sweep-single` (one chosen output swept to itself: 1 input,
    /// 2 outputs)
    pub carrier_mode: String,
    /// must match the wallets' --cloak-confirmations
    pub confirmations: u64,
    /// ordinary transfers per sender before any job, for the vanilla baseline
    pub baseline: usize,
    pub timeout: Duration,
}

// ---- tiny JSON-RPC client over curl -----------------------------------------

fn http_post(url: &str, body: &str) -> String {
    let out = Command::new("curl")
        .args(["-s", "--max-time", "900", "-X", "POST", url, "-H", "Content-Type: application/json", "-d", body])
        .output()
        .expect("curl must be installed");
    assert!(out.status.success(), "curl {url} failed");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn json_rpc(host: &str, method: &str, params: &str) -> String {
    let body = format!(r#"{{"jsonrpc":"2.0","id":"0","method":"{method}","params":{params}}}"#);
    http_post(&format!("http://{host}/json_rpc"), &body)
}

/// The value after `"key":` — a string's contents or a bare number/literal.
fn json_field(resp: &str, key: &str) -> Option<String> {
    let pat = format!("\"{key}\"");
    let start = resp.find(&pat)? + pat.len();
    let rest = resp[start..].trim_start().strip_prefix(':')?.trim_start();
    if let Some(s) = rest.strip_prefix('"') {
        return Some(s[..s.find('"')?].to_string());
    }
    let end = rest.find(|c: char| c == ',' || c == '}' || c == '\n').unwrap_or(rest.len());
    Some(rest[..end].trim().to_string())
}

fn json_error(resp: &str) -> Option<String> {
    if resp.contains("\"error\"") {
        Some(json_field(resp, "message").unwrap_or_else(|| resp.to_string()))
    } else {
        None
    }
}

// ---- chain ---------------------------------------------------------------------

fn chain_height(cfg: &Config) -> u64 {
    let r = json_rpc(&cfg.daemon, "get_block_count", "{}");
    json_field(&r, "count").and_then(|c| c.parse().ok()).unwrap_or_else(|| panic!("get_block_count: {r}"))
}

/// Advances the chain by `n` blocks: mines them on regtest, waits otherwise.
fn advance(cfg: &Config, miner: &str, n: u64) {
    if n == 0 {
        return;
    }
    if cfg.regtest {
        let r = json_rpc(&cfg.daemon, "generateblocks", &format!(r#"{{"amount_of_blocks":{n},"wallet_address":"{miner}"}}"#));
        if let Some(e) = json_error(&r) {
            panic!("generateblocks: {e}");
        }
    } else {
        let target = chain_height(cfg) + n;
        while chain_height(cfg) < target {
            std::thread::sleep(Duration::from_secs(10));
        }
    }
}

// ---- public wallets --------------------------------------------------------------

struct PublicWallet {
    party: String,
    rpc: String,
    cloak: PathBuf,
    address: String,
    swept: std::cell::RefCell<std::collections::HashSet<String>>,
}

impl PublicWallet {
    fn open(cfg: &Config, party: &str) -> Self {
        let rpc = cfg
            .wallets
            .iter()
            .find(|(p, _)| p == party)
            .map(|(_, r)| r.clone())
            .unwrap_or_else(|| panic!("no --wallet-rpc for {party}"));
        let r = json_rpc(&rpc, "open_wallet", &format!(r#"{{"filename":"{party}","password":""}}"#));
        if json_error(&r).is_some() {
            let r = json_rpc(&rpc, "create_wallet", &format!(r#"{{"filename":"{party}","password":"","language":"English"}}"#));
            if let Some(e) = json_error(&r) {
                panic!("create_wallet {party}: {e}");
            }
        }
        let r = json_rpc(&rpc, "get_address", r#"{"account_index":0}"#);
        let address = json_field(&r, "address").unwrap_or_else(|| panic!("get_address {party}: {r}"));
        let cloak = cfg.work.join(party).join("cloak");
        fs::create_dir_all(cloak.join("outbox")).unwrap();
        Self { party: party.into(), rpc, cloak, address, swept: Default::default() }
    }

    fn refresh(&self) {
        json_rpc(&self.rpc, "refresh", "{}");
    }

    fn unlocked_balance(&self) -> u64 {
        let r = json_rpc(&self.rpc, "get_balance", r#"{"account_index":0}"#);
        json_field(&r, "unlocked_balance").and_then(|b| b.parse().ok()).unwrap_or(0)
    }

    /// One ordinary transfer to itself; returns its hash and how long the wallet
    /// took to build and submit it.
    fn transfer(&self, amount: u64) -> Result<(String, f64), String> {
        let params = format!(r#"{{"destinations":[{{"amount":{amount},"address":"{}"}}],"priority":0,"get_tx_key":false}}"#, self.address);
        let t = Instant::now();
        let r = json_rpc(&self.rpc, "transfer", &params);
        let secs = t.elapsed().as_secs_f64();
        if let Some(e) = json_error(&r) {
            return Err(e);
        }
        let hash = json_field(&r, "tx_hash").ok_or_else(|| format!("no tx_hash in {r}"))?;
        Ok((hash, secs))
    }

    /// Sweeps one unlocked output it has not swept before to itself: a
    /// 1-input, 2-output transaction.
    fn sweep_single(&self) -> Result<(String, f64), String> {
        let r = json_rpc(&self.rpc, "incoming_transfers", r#"{"transfer_type":"available","account_index":0}"#);
        if let Some(e) = json_error(&r) {
            return Err(e);
        }
        let key_image = r
            .split("\"amount\"")
            .skip(1)
            .filter(|t| json_field(t, "unlocked").map_or(true, |u| u == "true"))
            .filter_map(|t| json_field(t, "key_image"))
            .find(|ki| !ki.is_empty() && !self.swept.borrow().contains(ki))
            .ok_or_else(|| "no unlocked output left to sweep".to_string())?;
        let params = format!(r#"{{"address":"{}","key_image":"{key_image}","priority":0,"get_tx_key":false}}"#, self.address);
        let t = Instant::now();
        let r = json_rpc(&self.rpc, "sweep_single", &params);
        let secs = t.elapsed().as_secs_f64();
        if let Some(e) = json_error(&r) {
            return Err(e);
        }
        self.swept.borrow_mut().insert(key_image);
        let hash = json_field(&r, "tx_hash").ok_or_else(|| format!("no tx_hash in {r}"))?;
        Ok((hash, secs))
    }

    /// One ordinary public transaction, made the configured way.
    fn send(&self, cfg: &Config) -> Result<(String, f64), String> {
        match cfg.carrier_mode.as_str() {
            "sweep-single" => self.sweep_single(),
            _ => self.transfer(cfg.carrier_amount),
        }
    }

    fn job_phase(&self) -> Option<u32> {
        let state = fs::read_to_string(self.cloak.join("active.state")).ok()?;
        state.lines().find_map(|l| l.strip_prefix("phase ")).and_then(|p| p.trim().parse().ok())
    }
}

// ---- hidden receiving keys (DataHide) ---------------------------------------------

/// Creates (once) `<work>/<party>/recv.key` with a deterministic DataHide key
/// pair and returns the public key `Y` as hex.
fn datahide_key(cfg: &Config, party: &str) -> String {
    let dir = cfg.work.join(party);
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join("recv.key");
    if !path.exists() {
        let seed = hex::encode(format!("cloakchain-e2e-{party}"));
        let out = Command::new(&cfg.scan_bin).args(["keygen", "--seed", &seed]).output().expect("run cloakchain-scan keygen");
        assert!(out.status.success(), "cloakchain-scan keygen failed");
        fs::write(&path, &out.stdout).unwrap();
    }
    let text = fs::read_to_string(&path).unwrap();
    text.lines().find_map(|l| l.strip_prefix("Y ")).expect("Y in recv.key").trim().to_string()
}

// ---- posting and recovering ---------------------------------------------------------

struct Posted {
    label: String,
    entry_bytes: usize,
    body_txids: Vec<String>,
    root_txid: String,
    /// build+submit time of transfers that carried hidden data, and of those
    /// that did not (spent waiting for the root's confirmations)
    carrier_secs: Vec<f64>,
    plain_secs: Vec<f64>,
    post_secs: f64,
    recover_secs: f64,
    scan_candidates: u64,
    scan_secs: f64,
}

fn rho_of(entry: &BoardEntry) -> String {
    let low = |fr: &Fr| hex::encode(&ark_serialize_bytes(fr)[..32]);
    format!("{}{}{}", low(&entry.nullifiers[0]), low(&entry.output_commitments[0]), low(&entry.tags[0]))
}

/// Hands `entry` to `wallet`'s transport for the holder of `recipient_y` and
/// drives ordinary transfers until the root is committed.
fn post(cfg: &Config, seq: usize, label: &str, wallet: &PublicWallet, recipient_y: &str, payload: &[u8], rho: &str) -> Posted {
    let id = format!("{seq:03}_{}", label.replace(|c: char| !c.is_ascii_alphanumeric(), "_"));
    let job = format!("Y {recipient_y}\nrho {rho}\npayload {}\n", hex::encode(payload));
    let tmp = wallet.cloak.join("outbox").join(format!("{id}.tmp"));
    fs::write(&tmp, job).unwrap();
    fs::rename(&tmp, wallet.cloak.join("outbox").join(format!("{id}.job"))).unwrap();
    println!("\n  [{}] queued {} bytes for the public wallet ({id})", wallet.party, payload.len());

    let done = wallet.cloak.join("sent").join(format!("{id}.done"));
    let t0 = Instant::now();
    let mut sent: Vec<(String, f64)> = Vec::new();
    let mut root_wait_done = false;
    while !done.exists() {
        assert!(t0.elapsed() < cfg.timeout, "{id}: timed out waiting for the transport");
        if wallet.job_phase() == Some(1) && !root_wait_done {
            // body complete: give its carriers the confirmations the root waits for
            println!("  [{}] body carriers posted; waiting {} confirmations before the root", wallet.party, cfg.confirmations);
            advance(cfg, &wallet.address, cfg.confirmations);
            wallet.refresh();
            root_wait_done = true;
        }
        match wallet.send(cfg) {
            Ok((hash, secs)) => {
                println!("  [{}] transfer {hash} built and sent in {secs:.2}s", wallet.party);
                sent.push((hash, secs));
            }
            Err(e) => println!("  [{}] transfer not possible yet: {e}", wallet.party),
        }
        advance(cfg, &wallet.address, 1);
        wallet.refresh();
    }
    let post_secs = t0.elapsed().as_secs_f64();

    let record = fs::read_to_string(&done).unwrap();
    let root_txid = record
        .lines()
        .find_map(|l| l.strip_prefix("root "))
        .and_then(|l| l.split_whitespace().next())
        .expect("root in .done")
        .to_string();
    let body_txids: Vec<String> = record.lines().filter_map(|l| l.strip_prefix("body ")).map(|s| s.trim().to_string()).collect();
    let carries = |h: &String| *h == root_txid || body_txids.contains(h);
    let carrier_secs = sent.iter().filter(|(h, _)| carries(h)).map(|(_, s)| *s).collect();
    let plain_secs = sent.iter().filter(|(h, _)| !carries(h)).map(|(_, s)| *s).collect();
    println!(
        "  [{}] {id}: {} body carrier(s) + root {root_txid} in {post_secs:.0}s",
        wallet.party,
        body_txids.len()
    );
    advance(cfg, &wallet.address, 1); // confirm the root
    Posted {
        label: label.into(),
        entry_bytes: payload.len(),
        body_txids,
        root_txid,
        carrier_secs,
        plain_secs,
        post_secs,
        recover_secs: 0.0,
        scan_candidates: 0,
        scan_secs: 0.0,
    }
}

/// Runs the recipient's scanner until it recovers the payload rooted in
/// `posted.root_txid`, and parses it.
fn recover(cfg: &Config, party: &str, miner: &str, posted: &mut Posted) -> Vec<u8> {
    let dir = cfg.work.join(party);
    let out_dir = dir.join("scan");
    let t0 = Instant::now();
    loop {
        assert!(t0.elapsed() < cfg.timeout, "{party}: payload never recovered");
        let out = Command::new(&cfg.scan_bin)
            .arg("scan")
            .args(["--daemon-address", &cfg.daemon])
            .arg("--key-file")
            .arg(dir.join("recv.key"))
            .arg("--out")
            .arg(&out_dir)
            .arg("--candidates")
            .output()
            .expect("run cloakchain-scan scan");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "cloakchain-scan failed: {}", String::from_utf8_lossy(&out.stderr));
        // "scanned heights a..b: C carriers, N candidates, P payloads, S s"
        if let Some(line) = stdout.lines().find(|l| l.starts_with("scanned heights")) {
            let nums: Vec<f64> = line
                .split(|c: char| c == ' ' || c == ',' || c == ':')
                .filter_map(|w| w.parse::<f64>().ok())
                .collect();
            if nums.len() >= 4 {
                posted.scan_candidates += nums[1] as u64;
                posted.scan_secs += nums[3];
            }
        }
        if let Ok(entries) = fs::read_dir(out_dir.join("inbox")) {
            for e in entries.flatten() {
                if !e.file_name().to_string_lossy().contains(&posted.root_txid) {
                    continue;
                }
                let text = fs::read_to_string(e.path()).unwrap();
                let hex_payload = text.lines().find_map(|l| l.strip_prefix("payload ")).expect("payload line");
                let bytes = hex::decode(hex_payload.trim()).expect("payload hex");
                posted.recover_secs = t0.elapsed().as_secs_f64();
                println!("  [{party}] recovered {} bytes from root {}", bytes.len(), posted.root_txid);
                return bytes;
            }
        }
        advance(cfg, miner, 1);
    }
}

fn stddev(v: &[f64]) -> f64 {
    if v.len() < 2 {
        return f64::NAN;
    }
    let m = mean(v);
    (v.iter().map(|x| (x - m) * (x - m)).sum::<f64>() / (v.len() - 1) as f64).sqrt()
}

/// `n` ordinary transactions per sender with nothing queued, each confirmed
/// before the next, timed like the carriers.
fn vanilla_baseline(cfg: &Config, senders: &[&PublicWallet], n: usize, out: &mut Vec<f64>) {
    for w in senders {
        assert!(w.job_phase().is_none(), "{}: a job is still active; the baseline would carry data", w.party);
        for _ in 0..n {
            match w.send(cfg) {
                Ok((_, secs)) => out.push(secs),
                Err(e) => println!("  [{}] baseline transfer failed: {e}", w.party),
            }
            advance(cfg, &w.address, 1);
            w.refresh();
        }
    }
}

fn mean(v: &[f64]) -> f64 {
    if v.is_empty() {
        f64::NAN
    } else {
        v.iter().sum::<f64>() / v.len() as f64
    }
}

// ---- the flow ---------------------------------------------------------------------

pub fn run_e2e(cfg: Config) {
    assert_eq!(MAX_INPUTS, 1, "--e2e runs 1-input spends: build without --features two-inputs");
    assert_eq!(MAX_OUTPUTS, 1, "--e2e runs 1-output spends: build with --features single-output");
    fs::create_dir_all(&cfg.work).unwrap();

    let genesis = Party::genesis();
    let alice = Party::new("Alice", 1);
    let bob = Party::new("Bob", 2);
    let carol = Party::new("Carol", 3);
    let y_alice = datahide_key(&cfg, "alice");
    let y_bob = datahide_key(&cfg, "bob");
    let y_carol = datahide_key(&cfg, "carol");

    let w_genesis = PublicWallet::open(&cfg, "genesis");
    let w_alice = PublicWallet::open(&cfg, "alice");
    let w_bob = PublicWallet::open(&cfg, "bob");
    let senders = [&w_genesis, &w_alice, &w_bob];

    if cfg.regtest {
        // one coinbase output per block, each spendable as its own input
        for w in senders {
            println!("Mining 100 blocks to {}'s public wallet", w.party);
            advance(&cfg, &w.address, 100);
        }
        advance(&cfg, &w_genesis.address, 70); // unlock all coinbase outputs
    }
    for w in senders {
        w.refresh();
        println!("{}: unlocked balance {} atomic units", w.party, w.unlocked_balance());
    }

    // Vanilla baseline: the same wallets with nothing queued embed nothing. Each
    // wallet's first transfer warms it up and is discarded; half the samples are
    // taken here and half after the chain, so they bracket the carriers in time.
    let mut vanilla_secs = Vec::new();
    for w in senders {
        let _ = w.send(&cfg);
        advance(&cfg, &w.address, 1);
        w.refresh();
    }
    vanilla_baseline(&cfg, &senders, cfg.baseline.div_ceil(2), &mut vanilla_secs);

    let mut setup_stats: Vec<SetupStats> = Vec::new();
    let keys = Keys::setup(&mut setup_stats);
    let mut stats: Vec<ProveStats> = Vec::new();
    let mut history = History::new();
    let mut posts: Vec<Posted> = Vec::new();
    assert!(matches!(cfg.carrier_mode.as_str(), "transfer" | "sweep-single"), "--carrier-mode is transfer or sweep-single");

    // ---- genesis mints 100 to Alice ----
    println!("\n--- Genesis mints 100 units to Alice ---");
    let genesis_coin = coin(0xA1, 100, genesis.pk_p);
    let alice_coin = coin(0xA2, 100, alice.pk_p);
    let mint = prove_spend("Genesis mint", &keys, &history, &genesis, std::slice::from_ref(&genesis_coin), &[(alice_coin.clone(), alice.enc_pk)], &[], &mut stats);
    let mut posted = post(&cfg, 1, "genesis mint", &w_genesis, &y_alice, &mint.entry.to_bytes(), &rho_of(&mint.entry));
    let entry = BoardEntry::from_bytes(&recover(&cfg, "alice", &w_genesis.address, &mut posted)).expect("the recovered payload must parse as an entry");
    assert_eq!(entry, mint.entry, "the transport must deliver the entry unchanged");
    posts.push(posted);
    let mint = ProvenSpend { entry, proven: mint.proven };
    let mint_slot = history.append(&mint.entry);
    let wrapped_mint = wrap_spend("Wrap genesis proof", &keys, &mint.proven, &history, &mut stats);
    receive(&alice, &alice_coin, &mint, mint_slot, &history);

    // ---- Alice pays Bob 100 ----
    println!("\n--- Alice pays Bob 100 units ---");
    let bob_coin = coin(0xB1, 100, bob.pk_p);
    let alice_spend = prove_spend(
        "Alice -> Bob",
        &keys,
        &history,
        &alice,
        std::slice::from_ref(&alice_coin),
        &[(bob_coin.clone(), bob.enc_pk)],
        &[Parent { spend: &mint, slot: mint_slot, latest: &mint.proven, wrapped: &wrapped_mint }],
        &mut stats,
    );
    let mut posted = post(&cfg, 2, "alice to bob", &w_alice, &y_bob, &alice_spend.entry.to_bytes(), &rho_of(&alice_spend.entry));
    let entry = BoardEntry::from_bytes(&recover(&cfg, "bob", &w_alice.address, &mut posted)).expect("the recovered payload must parse as an entry");
    assert_eq!(entry, alice_spend.entry, "the transport must deliver the entry unchanged");
    posts.push(posted);
    let alice_spend = ProvenSpend { entry, proven: alice_spend.proven };
    let alice_slot = history.append(&alice_spend.entry);
    let wrapped_alice = wrap_spend("Wrap Alice's spend", &keys, &alice_spend.proven, &history, &mut stats);
    receive(&bob, &bob_coin, &alice_spend, alice_slot, &history);
    let (latest_alice, wrapped_latest) = fold_window(&keys, &history, &alice_spend, alice_slot, wrapped_alice, &mut stats);

    // ---- Bob pays Carol 100 ----
    println!("\n--- Bob pays Carol 100 units ---");
    let carol_coin = coin(0xC1, 100, carol.pk_p);
    let bob_spend = prove_spend(
        "Bob -> Carol",
        &keys,
        &history,
        &bob,
        std::slice::from_ref(&bob_coin),
        &[(carol_coin.clone(), carol.enc_pk)],
        &[Parent { spend: &alice_spend, slot: alice_slot, latest: &latest_alice, wrapped: &wrapped_latest }],
        &mut stats,
    );
    let mut posted = post(&cfg, 3, "bob to carol", &w_bob, &y_carol, &bob_spend.entry.to_bytes(), &rho_of(&bob_spend.entry));
    let entry = BoardEntry::from_bytes(&recover(&cfg, "carol", &w_bob.address, &mut posted)).expect("the recovered payload must parse as an entry");
    assert_eq!(entry, bob_spend.entry, "the transport must deliver the entry unchanged");
    posts.push(posted);
    let bob_spend = ProvenSpend { entry, proven: bob_spend.proven };
    let bob_slot = history.append(&bob_spend.entry);
    receive(&carol, &carol_coin, &bob_spend, bob_slot, &history);
    println!("  End of chain: every entry went through the public wallets and the chain.");
    vanilla_baseline(&cfg, &senders, cfg.baseline / 2, &mut vanilla_secs);

    print_setup_table(&setup_stats);
    print_prove_table(&stats);

    print_transport(&cfg, &posts, &vanilla_secs);
    Keys::remove_proving_keys();
}

/// The public-transport table: per payload, its carriers and timings, and the
/// vanilla vs carrier transaction-generation times (Table 2b, Fig. 5).
fn print_transport(cfg: &Config, posts: &[Posted], vanilla_secs: &[f64]) {
    let mode = if cfg.carrier_mode == "sweep-single" { "sweep_single carriers (1 input, 2 outputs)".to_string() } else { format!("transfer carriers of {} atomic units", cfg.carrier_amount) };
    println!("\nPublic transport ({} chain, {mode})", if cfg.regtest { "regtest" } else { "live" });
    println!(
        "{:<16} {:>7} {:>6} {:>9} {:>11} {:>10} {:>11} {:>9} {:>11}",
        "Payload", "Bytes", "Nodes", "Carriers", "Carrier tx", "Post", "Recover", "Scan", "Candidates"
    );
    let mut all_carrier = Vec::new();
    for p in posts {
        all_carrier.extend_from_slice(&p.carrier_secs);
        println!(
            "{:<16} {:>7} {:>6} {:>9} {:>10.2}s {:>9.0}s {:>10.0}s {:>8.1}s {:>11}",
            p.label,
            p.entry_bytes,
            p.entry_bytes.div_ceil(208),
            p.body_txids.len() + 1,
            mean(&p.carrier_secs),
            p.post_secs,
            p.recover_secs,
            p.scan_secs,
            p.scan_candidates
        );
        if !p.plain_secs.is_empty() {
            println!("{:<16} {} transfer(s) without data while the root waited", "", p.plain_secs.len());
        }
    }
    println!(
        "Public transaction generation: vanilla {:.3}s ± {:.3} (n={}), carrying hidden data {:.3}s ± {:.3} (n={})",
        mean(vanilla_secs),
        stddev(vanilla_secs),
        vanilla_secs.len(),
        mean(&all_carrier),
        stddev(&all_carrier),
        all_carrier.len()
    );
    println!("Scan: wall time of the recipient's walk over the chain via RPC (mostly fetching blocks from the");
    println!("daemon), and the candidates it checked. Carrier inputs per transaction are listed in");
    println!("<work>/<recipient>/scan/candidates.txt.");
    println!("Per-candidate check cost in isolation: cloakchain-scan bench.");
}

/// Deterministic pseudo-random bytes (SHA-256 in counter mode).
fn pseudo_random(n: usize, seed: u64) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    let mut out = Vec::with_capacity(n + 32);
    let mut ctr = 0u64;
    while out.len() < n {
        let mut h = Sha256::new();
        h.update(b"cloakchain-artifact");
        h.update(seed.to_le_bytes());
        h.update(ctr.to_le_bytes());
        out.extend_from_slice(&h.finalize());
        ctr += 1;
    }
    out.truncate(n);
    out
}

/// `--e2e --transport-only`: the public transport alone, with no proving. The
/// genesis party's public wallet carries pseudo-random payloads of the given
/// sizes (by default the paper's 918 B and 1371 B hidden transactions) to Carol's
/// scanner, which must recover them byte for byte. Checks Table 2b's carrier
/// counts and Fig. 5's public-wallet times for the configured carrier shape.
pub fn run_transport(cfg: Config, sizes: &[usize]) {
    assert!(matches!(cfg.carrier_mode.as_str(), "transfer" | "sweep-single"), "--carrier-mode is transfer or sweep-single");
    fs::create_dir_all(&cfg.work).unwrap();
    let y_carol = datahide_key(&cfg, "carol");
    let w = PublicWallet::open(&cfg, "genesis");
    let senders = [&w];
    if cfg.regtest {
        println!("Mining 150 blocks to genesis's public wallet");
        advance(&cfg, &w.address, 150);
        advance(&cfg, &w.address, 70); // unlock all coinbase outputs
    }
    w.refresh();
    println!("genesis: unlocked balance {} atomic units", w.unlocked_balance());
    let mut vanilla_secs = Vec::new();
    let _ = w.send(&cfg); // warm-up, discarded
    advance(&cfg, &w.address, 1);
    w.refresh();
    vanilla_baseline(&cfg, &senders, cfg.baseline.div_ceil(2), &mut vanilla_secs);

    let mut posts = Vec::new();
    for (i, &n) in sizes.iter().enumerate() {
        let payload = pseudo_random(n, i as u64);
        let rho = hex::encode(pseudo_random(96, 1000 + i as u64));
        let mut posted = post(&cfg, i + 1, &format!("payload {n} B"), &w, &y_carol, &payload, &rho);
        let got = recover(&cfg, "carol", &w.address, &mut posted);
        assert_eq!(got, payload, "the transport must deliver the payload unchanged");
        println!("  [carol] payload of {n} B recovered byte for byte");
        posts.push(posted);
    }
    vanilla_baseline(&cfg, &senders, cfg.baseline / 2, &mut vanilla_secs);
    print_transport(&cfg, &posts, &vanilla_secs);
    println!("Transport check passed: {} payload(s) delivered.", posts.len());
}
