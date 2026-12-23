# `lean-xmss`

Safe Rust API for leanXMSS post-quantum signatures, using the formally verified `xmss_verify`
assembly on Linux (`x86_64` and `aarch64`) and pure Rust elsewhere.

```rust
use lean_xmss::{PublicKey, SecretKey, Signature};

let key = SecretKey::from_seed_pruned([7; 32], 4)?;
let message = [0x42; 40];
let signature = key.sign(&message, 0)?;
key.public_key().verify(&message, &signature)?;
```

Run tests from `bindings/`:

```sh
cargo test --release -p lean-xmss
```
