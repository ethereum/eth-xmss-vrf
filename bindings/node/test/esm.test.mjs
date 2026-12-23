import assert from 'node:assert/strict'
import test from 'node:test'

import {
  LOG_LIFETIME,
  MESSAGE_LEN,
  PROTOCOL_VERSION,
  PUBLIC_KEY_LEN,
  SEED_LEN,
  SIGNATURE_LEN,
  SecretKey,
  verify,
} from '../index.js'

test('named imports resolve', () => {
  assert.equal(typeof verify, 'function')
  assert.ok(PROTOCOL_VERSION >= 1)
  assert.equal(PUBLIC_KEY_LEN, 40)
  assert.equal(MESSAGE_LEN, 40)
  assert.equal(SEED_LEN, 32)
  assert.equal(SIGNATURE_LEN, 2264)
  assert.equal(LOG_LIFETIME, 32)
  assert.equal(typeof SecretKey.fromSeedPruned, 'function')
})
