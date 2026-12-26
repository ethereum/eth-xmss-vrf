# Java bindings (`org.ethereum.ethxmssvrf`)

Java 25 FFM bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64`
and `aarch64`), both leanXMSS and leanVRF verification run the formally verified `xmss_verify` and
`vrf_verify` assembly.

## Build and test

```sh
gradle -p bindings/java test
```
