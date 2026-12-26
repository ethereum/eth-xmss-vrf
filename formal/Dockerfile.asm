# Reproducible assembly builder & pinned-artifact verifier for leanXMSS / leanVRF.
#
# Pins the exact rustc toolchain (1.99.1) + bare-metal targets + clang/python3 needed to
# regenerate `formal/verified_asm/xmss-verify-{x86_64,aarch64}.{s,aligns}` byte-for-byte
# from `src/xmss/verify.rs` and `formal/verified_asm/xmss_entry.rs` on any host.
#
# Verify the committed XMSS assembly matches Rust source byte-for-byte:
#   docker build -f formal/Dockerfile.asm -t lean-xmss-asm .
#   docker run --rm -v "$PWD:/work:ro" -w /work lean-xmss-asm
#
# Regenerate into a host output directory:
#   docker run --rm -v "$PWD:/work:ro" -v "$PWD/out:/out" -w /work lean-xmss-asm \
#     --scheme xmss --out-dir /out
FROM rust:1.99.1-slim

RUN apt-get update && apt-get install -y --no-install-recommends \
      clang \
      lld \
      python3 \
    && rm -rf /var/lib/apt/lists/*

RUN rustup component add llvm-tools && \
    rustup target add x86_64-unknown-none aarch64-unknown-none-softfloat

WORKDIR /work

ENTRYPOINT ["./formal/scripts/gen-asm.sh"]
CMD ["--scheme", "xmss", "--verify-pinned"]
