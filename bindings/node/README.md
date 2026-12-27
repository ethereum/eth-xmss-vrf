# `@kevaundray/eth-xmss-vrf`

Node.js bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64`
and `aarch64`), both leanXMSS and leanVRF verification run the formally verified `xmss_verify` and
`vrf_verify` assembly.

## Installation

Requires Node.js 18.17+. Prebuilt native addons are distributed via platform `optionalDependencies`
on [npm](https://www.npmjs.com/package/@kevaundray/eth-xmss-vrf) for Linux (`x64`, `arm64`, glibc),
macOS (`arm64`, `x64`), and Windows (`x64`):

```sh
npm install @kevaundray/eth-xmss-vrf
# or: pnpm add @kevaundray/eth-xmss-vrf
# or: yarn add @kevaundray/eth-xmss-vrf
```

## Example

```js
import {
  SEED_LEN,
  XMSS_MESSAGE_LEN,
  VrfSecretKey,
  XmssSecretKey,
  vrfVerify,
  xmssVerify,
} from '@kevaundray/eth-xmss-vrf'

const xmssKey = await XmssSecretKey.fromSeed(new Uint8Array(SEED_LEN).fill(1), 4)
const message = new Uint8Array(XMSS_MESSAGE_LEN).fill(0x42)
const signature = await xmssKey.sign(message, 0)
const validSig = xmssVerify(xmssKey.publicKey, message, signature)

const vrfKey = await VrfSecretKey.fromSeed(new Uint8Array(SEED_LEN).fill(9), 100, 199)
const proof = await vrfKey.prove(150)
const validVrf = vrfVerify(vrfKey.publicKey, 150, proof)
```

## Building from source

Requires Rust (1.88+), Node.js 18.17+, and on Linux `clang` plus `rustup component add llvm-tools`:

```sh
cd bindings/node
npm install
npm run build
npm test
```
