# Java bindings (`org.ethereum.leanxmss`)

Java 25 FFM bindings for leanXMSS post-quantum signatures. On Linux (`x86_64` and `aarch64`),
verification runs the formally verified `xmss_verify` assembly.

## Build and test

```sh
gradle -p bindings/java test
```
