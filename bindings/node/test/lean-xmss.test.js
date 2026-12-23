const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const test = require('node:test')

const xmss = require('../index.js')

const seed = (byte) => new Uint8Array(xmss.SEED_LEN).fill(byte)
const REPO_ROOT = path.resolve(__dirname, '..', '..', '..')
const KNOWN_ANSWER = path.join(REPO_ROOT, 'tests', 'lean_xmss', 'known_answer.hex')
const REJECTS = path.join(REPO_ROOT, 'tests', 'lean_xmss', 'known_answer_rejects.hex')

test('signs and verifies across range (Uint8Array and Buffer)', async () => {
  const message = new Uint8Array(xmss.MESSAGE_LEN).fill(0x42)
  const other = Buffer.alloc(xmss.MESSAGE_LEN, 0x43)

  const key = await xmss.SecretKey.fromSeedPruned(seed(1), 3)
  assert.equal(key.firstLeafIndex, 0)
  assert.equal(key.lastLeafIndex, 7)
  assert.equal(key.publicKey.length, xmss.PUBLIC_KEY_LEN)

  const signature = await key.sign(message, 5)
  assert.equal(signature.length, xmss.SIGNATURE_LEN)
  assert.equal(signature.readUInt32BE(0), 5)

  assert.equal(xmss.verify(key.publicKey, message, signature), true)
  assert.equal(xmss.verify(key.publicKey, other, signature), false)

  const moved = Buffer.from(signature)
  moved.writeUInt32BE(6, 0)
  assert.equal(xmss.verify(key.publicKey, message, moved), false)

  // Wrong lengths throw.
  assert.throws(() => xmss.verify(key.publicKey.subarray(1), message, signature))
  assert.throws(() => xmss.verify(key.publicKey, message.subarray(1), signature))
  assert.throws(() => xmss.verify(key.publicKey, message, signature.subarray(1)))

  await assert.rejects(key.sign(message, 8), /outside the key's range/)
  await assert.rejects(xmss.SecretKey.fromSeedPruned(seed(1), 33), /above 32/)
  await assert.rejects(xmss.SecretKey.fromSeedPruned(seed(1), -1), /integer in \[0/)
  await assert.rejects(xmss.SecretKey.fromSeedPruned(seed(1), 1.5), /integer in \[0/)
})

test('bad argument lengths reject promises consistently', async () => {
  await assert.rejects(xmss.SecretKey.fromBytes(Buffer.alloc(31, 1)), /seed must be 32 bytes/)
  await assert.rejects(xmss.SecretKey.fromSeed(Buffer.alloc(31, 1)), /seed must be 32 bytes/)
})

test('round trips secret key through bytes and cache', async () => {
  const message = Buffer.alloc(xmss.MESSAGE_LEN, 7)
  const key = await xmss.SecretKey.fromSeedPruned(seed(7), 4)
  const cache = key.cacheToBytes()

  const restored = await xmss.SecretKey.fromSeedPruned(key.toBytes(), 4)
  assert.deepEqual(restored.publicKey, key.publicKey)

  const loaded = await xmss.SecretKey.fromCacheBytes(seed(7), key.publicKey, cache)
  assert.deepEqual(loaded.publicKey, key.publicKey)
  assert.deepEqual([loaded.firstLeafIndex, loaded.lastLeafIndex], [0, 15])
  assert.deepEqual(loaded.cacheToBytes(), cache)
  const signature = await loaded.sign(message, 3)
  assert.deepEqual(signature, await key.sign(message, 3))
  assert.equal(xmss.verify(key.publicKey, message, signature), true)

  const tampered = Buffer.from(cache)
  tampered[tampered.length - 1] ^= 1
  const other = (await xmss.SecretKey.fromSeedPruned(seed(8), 4)).publicKey
  for (const [publicKey, bytes] of [[key.publicKey, cache.subarray(1)], [key.publicKey, tampered], [other, cache]]) {
    await assert.rejects(xmss.SecretKey.fromCacheBytes(seed(7), publicKey, bytes), /not this leanXMSS key's tree cache/)
  }
})

test('known answer verifies and all reject vectors fail', () => {
  const [pkHex, sigHex] = fs.readFileSync(KNOWN_ANSWER, 'utf8').trim().split(/\s+/)
  const pk = Buffer.from(pkHex, 'hex')
  const sig = Buffer.from(sigHex, 'hex')
  const msg = Buffer.from(Array.from({ length: 40 }, (_, i) => (7 * i + 3) % 256))
  assert.equal(xmss.verify(pk, msg, sig), true)

  const moved = Buffer.from(sig)
  moved.writeUInt32BE((sig.readUInt32BE(0) + 1) >>> 0, 0)
  assert.equal(xmss.verify(pk, msg, moved), false)

  const lines = fs.readFileSync(REJECTS, 'utf8').trim().split('\n')
  assert.equal(lines.length, 11)
  for (const line of lines) {
    const space = line.indexOf(' ')
    const name = line.slice(0, space)
    const raw = Buffer.from(line.slice(space + 1).replace(/\s+/g, ''), 'hex')
    const rpk = raw.subarray(0, 40)
    const rmsg = raw.subarray(40, 80)
    const rsig = raw.subarray(80)
    assert.equal(xmss.verify(rpk, rmsg, rsig), false, `expected reject for ${name}`)
  }
})

test('exports protocol version and size constants', () => {
  assert.ok(Number.isInteger(xmss.PROTOCOL_VERSION) && xmss.PROTOCOL_VERSION >= 1)
  assert.equal(xmss.PUBLIC_KEY_LEN, 40)
  assert.equal(xmss.MESSAGE_LEN, 40)
  assert.equal(xmss.SEED_LEN, 32)
  assert.equal(xmss.SIGNATURE_LEN, 2264)
  assert.equal(xmss.LOG_LIFETIME, 32)
})
