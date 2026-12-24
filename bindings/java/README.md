# Java bindings (`org.ethereum.ethxmssvrf`)

Java 25 FFM bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64`
and `aarch64`), XMSS verification runs the formally verified `xmss_verify` assembly.

## Build and test

```sh
gradle -p bindings/java test
```
