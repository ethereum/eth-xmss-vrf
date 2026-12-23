# `@ethereum/lean-xmss`

Node.js bindings for leanXMSS post-quantum signatures. On Linux (`x86_64` and `aarch64`),
verification runs the formally verified `xmss_verify` assembly.

## Build and test

```sh
cd bindings/node
npm install
npm run build
npm test
```

## Example

```js
import { MESSAGE_LEN, SEED_LEN, SecretKey, verify } from '@ethereum/lean-xmss'

const key = await SecretKey.fromSeedPruned(new Uint8Array(SEED_LEN).fill(1), 4)
const message = new Uint8Array(MESSAGE_LEN).fill(0x42)
const signature = await key.sign(message, 0)
const valid = verify(key.publicKey, message, signature)
```
