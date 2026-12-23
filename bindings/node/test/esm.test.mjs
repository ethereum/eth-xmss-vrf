import assert from 'node:assert/strict'
import test from 'node:test'

import { PROTOCOL_VERSION, verify, XmssSecretKey } from '../facade.js'

test('named imports resolve', () => {
  assert.equal(typeof verify, 'function')
  assert.ok(PROTOCOL_VERSION >= 1)
  assert.equal(typeof XmssSecretKey.fromSeedPruned, 'function')
})
