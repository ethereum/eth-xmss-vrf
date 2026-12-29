# Java bindings (`org.ethereum.ethxmssvrf`)

Java 25 FFM bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64`
and `aarch64`), `xmssVerify` and `vrfVerify` call the bundled `libeth_xmss_vrf_native.so`, which
embeds the Lean 4–verified `xmss_verify` and `vrf_verify` assembly
([formal verification scope](https://github.com/ethereum/eth-xmss-vrf/blob/master/formal/README.md)).
CI verifies the pinned assembly and CI-built Linux shared libraries, while release workflows run
symbol checks and functional smoke tests; key generation, signing/proving, cache reconstruction,
and non-Linux verifiers are implemented in Rust and covered by unit, KAT, and differential tests
rather than Lean 4 proofs.

## Installation

Requires Java 25. Releases are published to a static Maven repository on GitHub Pages
(`https://ethereum.github.io/eth-xmss-vrf/maven`) as a single fat JAR bundling native libraries for
Linux (`x86_64`, `aarch64`, glibc 2.28+), macOS (universal `arm64`/`x86_64`), and Windows
(`x86_64`).

### Gradle (Kotlin DSL)

<!-- x-release-please-start-version -->
```kotlin
repositories {
    maven("https://ethereum.github.io/eth-xmss-vrf/maven")
}

dependencies {
    implementation("org.ethereum:eth-xmss-vrf:0.4.1")
}
```
<!-- x-release-please-end -->

### Maven (`pom.xml`)

<!-- x-release-please-start-version -->
```xml
<repositories>
  <repository>
    <id>ethereum-eth-xmss-vrf</id>
    <url>https://ethereum.github.io/eth-xmss-vrf/maven</url>
  </repository>
</repositories>

<dependencies>
  <dependency>
    <groupId>org.ethereum</groupId>
    <artifactId>eth-xmss-vrf</artifactId>
    <version>0.4.1</version>
  </dependency>
</dependencies>
```
<!-- x-release-please-end -->

### Direct fat JAR download

<!-- x-release-please-start-version -->
You can also download `eth-xmss-vrf-0.4.1.jar` directly from the
[GitHub Release](https://github.com/ethereum/eth-xmss-vrf/releases/tag/v0.4.1).
<!-- x-release-please-end -->

### JVM flags

Java 25 FFM requires granting native access at runtime:

- Classpath: `--enable-native-access=ALL-UNNAMED`
- Module path (JPMS): `--enable-native-access=org.ethereum.ethxmssvrf`

To load a locally built or custom native shared library instead of the bundled one, pass
`-Deth.xmss.vrf.native.path=/path/to/libeth_xmss_vrf_native.so` (or `.dylib` / `.dll`).

## Stateful XMSS signing

> **Warning:** **leanXMSS is stateful and this library does not persist used leaf indices.**
> Callers must durably and atomically reserve each `leafIndex` before calling `sign` (including
> across crashes, restarts, backups, and concurrent signer instances). Signing two different
> messages with the same `(seed, leafIndex)` breaks security.

## Example

```java
import org.ethereum.ethxmssvrf.*;

byte[] seed = new byte[EthXmssVrf.SEED_LENGTH];
byte[] msg = new byte[EthXmssVrf.XMSS_MESSAGE_LENGTH];

try (XmssSecretKey xmss = XmssSecretKey.fromSeed(seed, 4)) {
    byte[] pk = xmss.publicKey();
    byte[] sig = xmss.sign(msg, 0);
    boolean ok = EthXmssVrf.xmssVerify(pk, msg, sig);
}

try (VrfSecretKey vrf = VrfSecretKey.fromSeed(seed, 100, 199)) {
    byte[] pk = vrf.publicKey();
    byte[] proof = vrf.prove(150);
    boolean ok = EthXmssVrf.vrfVerify(pk, 150L, proof);
}
```

## Building from source

```sh
gradle -p bindings/java test
```
