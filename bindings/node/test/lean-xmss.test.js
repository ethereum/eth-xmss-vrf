const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const test = require('node:test')

const xmss = require('../facade.js')

const seed = (byte) => Buffer.alloc(32, byte)
const REPO_ROOT = path.resolve(__dirname, '..', '..', '..')
const KNOWN_ANSWER = path.join(REPO_ROOT, 'tests', 'lean_xmss', 'known_answer.hex')
const REJECTS = path.join(REPO_ROOT, 'tests', 'lean_xmss', 'known_answer_rejects.hex')

test('signs and verifies across range', async () => {
  const message = Buffer.alloc(40, 0x42)
  const other = Buffer.alloc(40, 0x43)

  const key = await xmss.XmssSecretKey.fromSeedPruned(seed(1), 3)
  assert.equal(key.firstLeafIndex, 0)
  assert.equal(key.lastLeafIndex, 7)
  assert.equal(key.publicKey.length, 40)

  const signature = await key.sign(message, 5)
  assert.equal(signature.length, 2264)
  assert.equal(signature.readUInt32BE(0), 5)

  xmss.verify(key.publicKey, message, signature)
  assert.throws(() => xmss.verify(key.publicKey, other, signature), /leanXMSS/)

  const moved = Buffer.from(signature)
  moved.writeUInt32BE(6, 0)
  assert.throws(() => xmss.verify(key.publicKey, message, moved), /leanXMSS/)

  await assert.rejects(key.sign(message, 8), /outside the key's range/)
  await assert.rejects(xmss.XmssSecretKey.fromSeedPruned(seed(1), 33), /above 32/)
})

test('a bad argument or extra argument rejects the Promise instead of throwing', async () => {
  const message = Buffer.alloc(40, 0x42)
  const key = await xmss.XmssSecretKey.fromSeedPruned(seed(1), 4)
  await assert.rejects(key.sign(message, 7n))
  await assert.rejects(key.sign(message))
  await assert.rejects(xmss.XmssSecretKey.fromSeedPruned(seed(1), '4'))
  await assert.rejects(xmss.XmssSecretKey.fromBytes(Buffer.alloc(31, 1)), /must be 32 bytes/)

  // Extra arguments are refused instead of silently ignored.
  await assert.rejects(xmss.XmssSecretKey.generate(4), TypeError)
  await assert.rejects(xmss.XmssSecretKey.fromSeed(seed(1), 4), TypeError)
  await assert.rejects(xmss.XmssSecretKey.fromBytes(seed(1), 4), TypeError)
  await assert.rejects(xmss.XmssSecretKey.fromSeedPruned(seed(1), 4, 99), /fromSeedPruned takes the seed and b/)
})

test('round trips secret key through bytes and cache', async () => {
  const message = Buffer.alloc(40, 7)
  const key = await xmss.XmssSecretKey.fromSeedPruned(seed(7), 4)
  const cache = key.cacheToBytes()

  const restored = await xmss.XmssSecretKey.fromSeedPruned(key.toBytes(), 4)
  assert.deepEqual(restored.publicKey, key.publicKey)

  const loaded = await xmss.XmssSecretKey.fromCacheBytes(seed(7), key.publicKey, cache)
  assert.deepEqual(loaded.publicKey, key.publicKey)
  assert.deepEqual([loaded.firstLeafIndex, loaded.lastLeafIndex], [0, 15])
  assert.deepEqual(loaded.cacheToBytes(), cache)
  const signature = await loaded.sign(message, 3)
  assert.deepEqual(signature, await key.sign(message, 3))
  xmss.verify(key.publicKey, message, signature)

  const tampered = Buffer.from(cache)
  tampered[tampered.length - 1] ^= 1
  const other = (await xmss.XmssSecretKey.fromSeedPruned(seed(8), 4)).publicKey
  for (const [publicKey, bytes] of [[key.publicKey, cache.subarray(1)], [key.publicKey, tampered], [other, cache]]) {
    await assert.rejects(xmss.XmssSecretKey.fromCacheBytes(seed(7), publicKey, bytes), /not this leanXMSS key's tree cache/)
  }
})

test('known answer verifies and all reject vectors fail', () => {
  const [pkHex, sigHex] = fs.readFileSync(KNOWN_ANSWER, 'utf8').trim().split(/\s+/)
  const pk = Buffer.from(pkHex, 'hex')
  const sig = Buffer.from(sigHex, 'hex')
  const msg = Buffer.from(Array.from({ length: 40 }, (_, i) => (7 * i + 3) % 256))
  xmss.verify(pk, msg, sig)

  const moved = Buffer.from(sig)
  moved.writeUInt32BE((sig.readUInt32BE(0) + 1) >>> 0, 0)
  assert.throws(() => xmss.verify(pk, msg, moved), /does not verify/)

  const lines = fs.readFileSync(REJECTS, 'utf8').trim().split('\n')
  assert.equal(lines.length, 11)
  for (const line of lines) {
    const space = line.indexOf(' ')
    const name = line.slice(0, space)
    const raw = Buffer.from(line.slice(space + 1).replace(/\s+/g, ''), 'hex')
    const rpk = raw.subarray(0, 40)
    const rmsg = raw.subarray(40, 80)
    const rsig = raw.subarray(80)
    assert.throws(() => xmss.verify(rpk, rmsg, rsig), /does not verify/, `expected reject for ${name}`)
  }
})

test('exports the protocol version', () => {
  assert.ok(Number.isInteger(xmss.PROTOCOL_VERSION) && xmss.PROTOCOL_VERSION >= 1)
})
