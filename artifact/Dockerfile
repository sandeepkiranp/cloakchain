# Build environment for the CloakChain artifact (see ARTIFACT-APPENDIX.md).
#
#   git submodule update --init --recursive        # fetches the Monero fork and its submodules
#   docker build -f artifact/Dockerfile -t cloakchain-artifact \
#     --build-arg CLOAKCHAIN_COMMIT=$(git rev-parse --short HEAD) \
#     --build-arg MONERO_COMMIT=$(git -C monero rev-parse --short HEAD) .
#   docker run --rm -it -v "$PWD/results:/artifact/results" cloakchain-artifact artifact/run.sh quick
#
# Pinned: base image digest, Rust toolchain (rust-toolchain), Rust crates (Cargo.lock),
# the Monero fork and its submodules (git submodule commits).
FROM ubuntu:22.04@sha256:b000e69a50ff940390233025e7a337fb8469b509e2334fa4d018ac30f3e18cdb

ARG JOBS=4
ENV DEBIAN_FRONTEND=noninteractive
# Rootless Podman maps a single uid, so apt cannot drop to its sandbox user; harmless in Docker.
RUN echo 'APT::Sandbox::User "root";' > /etc/apt/apt.conf.d/99sandbox-root
RUN apt-get update && apt-get install -y --no-install-recommends \
      build-essential cmake pkg-config git curl ca-certificates python3 \
      libssl-dev libzmq3-dev libunbound-dev libsodium-dev libunwind8-dev liblzma-dev \
      libreadline-dev libexpat1-dev libpgm-dev libhidapi-dev libusb-1.0-0-dev \
      libprotobuf-dev protobuf-compiler libudev-dev \
      libboost-chrono-dev libboost-date-time-dev libboost-filesystem-dev libboost-locale-dev \
      libboost-program-options-dev libboost-regex-dev libboost-serialization-dev \
      libboost-system-dev libboost-thread-dev \
    && rm -rf /var/lib/apt/lists/*

# Rust, at the version pinned in rust-toolchain
RUN curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain 1.96.0
ENV PATH=/root/.cargo/bin:$PATH

WORKDIR /artifact

# The public wallet: the CloakChain Monero fork (submodule monero/)
COPY monero /artifact/monero
RUN mkdir -p monero/build/release && cd monero/build/release \
    && cmake -D CMAKE_BUILD_TYPE=Release -D BUILD_TESTS=ON -D MANUAL_SUBMODULES=1 ../.. \
    && make -j"$JOBS" cloakchain_scan daemon wallet_rpc_server unit_tests \
    && rm -rf CMakeFiles src/*/CMakeFiles

# The hidden wallet
COPY Cargo.toml Cargo.lock rust-toolchain /artifact/
COPY lib /artifact/lib
COPY circuit-spend /artifact/circuit-spend
COPY circuit-wrap /artifact/circuit-wrap
COPY script /artifact/script
COPY vendor /artifact/vendor
RUN cargo build --release --locked -p cloakkchain-script --features groth16 \
    && cargo test --release --locked -p cloakkchain-lib --no-run

COPY artifact /artifact/artifact
COPY ARTIFACT-APPENDIX.md README.md /artifact/
ENV MONERO_BIN=/artifact/monero/build/release/bin
# The commits this image was built from (the build context has no .git), recorded in every run
ARG CLOAKCHAIN_COMMIT=unknown
ARG MONERO_COMMIT=unknown
ENV CLOAKCHAIN_COMMIT=$CLOAKCHAIN_COMMIT MONERO_COMMIT=$MONERO_COMMIT
CMD ["bash"]
