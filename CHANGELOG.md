# Changelog

## [0.8.1](https://github.com/ethereum/eth-xmss-vrf/compare/v0.8.0...v0.8.1) (2027-01-01)


### Bug Fixes

* **node:** copy verification inputs before calling proved verifiers ([#117](https://github.com/ethereum/eth-xmss-vrf/issues/117)) ([c19ed7f](https://github.com/ethereum/eth-xmss-vrf/commit/c19ed7f60c605b209287f5a61f4b2705d1863f64))

## [0.8.0](https://github.com/ethereum/eth-xmss-vrf/compare/v0.7.0...v0.8.0) (2026-12-31)


### Features

* **gpu:** cross-check one varying node per GPU batch during submit-poll overlap ([#110](https://github.com/ethereum/eth-xmss-vrf/issues/110)) ([b9b4ca1](https://github.com/ethereum/eth-xmss-vrf/commit/b9b4ca14c76cfde1d9d3e732fb3506b58c7c36dc))


### Bug Fixes

* **gpu:** harden per-batch cross-check pool, seed derivation, and tests ([#112](https://github.com/ethereum/eth-xmss-vrf/issues/112)) ([32270b8](https://github.com/ethereum/eth-xmss-vrf/commit/32270b8a9e66332132dd9605a601fb45b2b3a1bb))
* **xmss,vrf:** verify rebuilt subtree root against cached node on sign/prepare/prove ([#109](https://github.com/ethereum/eth-xmss-vrf/issues/109)) ([b9127bf](https://github.com/ethereum/eth-xmss-vrf/commit/b9127bf9a47048bf33aca325bb998c6fefeef27a))

## [0.7.0](https://github.com/ethereum/eth-xmss-vrf/compare/v0.6.1...v0.7.0) (2026-12-31)


### Features

* **xmss:** add 2-slot subtree cache and optional SecretKey::prepare_subtree ([#107](https://github.com/ethereum/eth-xmss-vrf/issues/107)) ([737b37b](https://github.com/ethereum/eth-xmss-vrf/commit/737b37b191decb16c349d40dc298b8ba242e056b))


### Performance Improvements

* **gpu:** simplify Keccak round loop and reduce WOTS absorption writes ([#99](https://github.com/ethereum/eth-xmss-vrf/issues/99)) ([8ebd6fa](https://github.com/ethereum/eth-xmss-vrf/commit/8ebd6fa682e75a3e3b5799a13a34cbc1cb057382))

## [0.6.1](https://github.com/ethereum/eth-xmss-vrf/compare/v0.6.0...v0.6.1) (2026-12-31)


### Performance Improvements

* **xmss:** lazily cache active 2^13 subtree in memory during signing ([#103](https://github.com/ethereum/eth-xmss-vrf/issues/103)) ([4884e09](https://github.com/ethereum/eth-xmss-vrf/commit/4884e09f63ec45496638b47f7a23e67bdce1ed8f))

## [0.6.0](https://github.com/ethereum/eth-xmss-vrf/compare/v0.5.0...v0.6.0) (2026-12-30)


### Features

* add --progress flag to get a sense of how long it takes ([#93](https://github.com/ethereum/eth-xmss-vrf/issues/93)) ([edfceb8](https://github.com/ethereum/eth-xmss-vrf/commit/edfceb873d6c4bef45b86560f749fab2c37860d0))

## [0.5.0](https://github.com/ethereum/eth-xmss-vrf/compare/v0.4.1...v0.5.0) (2026-12-30)


### Features

* **gpu:** cross-check GPU keygen output against CPU reference ([#94](https://github.com/ethereum/eth-xmss-vrf/issues/94)) ([8ffea40](https://github.com/ethereum/eth-xmss-vrf/commit/8ffea40d8151b531a7e491041badde034e421abf))


### Bug Fixes

* audit hardening across core keygen, CLI, bindings, and Go release workflow ([#87](https://github.com/ethereum/eth-xmss-vrf/issues/87)) ([15ed14b](https://github.com/ethereum/eth-xmss-vrf/commit/15ed14b912d17a1b5f42a741f841159b7843929c))
* **nim:** verify pinned SHA-256 digests for downloaded native archives ([#75](https://github.com/ethereum/eth-xmss-vrf/issues/75)) ([a5dbb9c](https://github.com/ethereum/eth-xmss-vrf/commit/a5dbb9cc08f334e2bf50a519e6704fc8c3156e61))
* **python-gpu:** skip software adapters in Windows smoke tests ([f1ebff1](https://github.com/ethereum/eth-xmss-vrf/commit/f1ebff14f50431d229271ae6421cb5b13e7d358a))


### Performance Improvements

* **cpu:** safe L1-fused keygen for leanXMSS ([#73](https://github.com/ethereum/eth-xmss-vrf/issues/73)) ([87dfec1](https://github.com/ethereum/eth-xmss-vrf/commit/87dfec1888637bceaac97d3668a22a9893232f7c))
* **gpu:** bit-interleaved Keccak-f[1600], 2-pass XMSS, and low-shmem VRF ([#66](https://github.com/ethereum/eth-xmss-vrf/issues/66)) ([fd36b55](https://github.com/ethereum/eth-xmss-vrf/commit/fd36b55558722a532d287cbfa3abd0bf08d2dc29))

## [0.4.1](https://github.com/ethereum/eth-xmss-vrf/compare/v0.4.0...v0.4.1) (2026-12-29)


### Bug Fixes

* **python:** document Windows SIGINT timer delay for 0.4.1 release ([#84](https://github.com/ethereum/eth-xmss-vrf/issues/84)) ([6511312](https://github.com/ethereum/eth-xmss-vrf/commit/6511312b8d697c2ee4ddee931c9370f235760f39))

## [0.4.0](https://github.com/ethereum/eth-xmss-vrf/compare/v0.3.0...v0.4.0) (2026-12-29)


### Features

* **gpu:** add leanVRF GPU keygen and eth-xmss-vrf-gpu Python package ([#57](https://github.com/ethereum/eth-xmss-vrf/issues/57)) ([e0e51ad](https://github.com/ethereum/eth-xmss-vrf/commit/e0e51ad0e91d91f737eb5a760a292ccc545a99dc))

## [0.3.0](https://github.com/ethereum/eth-xmss-vrf/compare/v0.2.0...v0.3.0) (2026-12-28)


### Features

* dynamic CPU keygen work queue, thread control, progress, and cancellation ([#68](https://github.com/ethereum/eth-xmss-vrf/issues/68)) ([44dc827](https://github.com/ethereum/eth-xmss-vrf/commit/44dc8271cf95af38d597e8d4c052e39009bd3b58))
* **python:** add Windows ARM64 (win_arm64) wheel build ([#64](https://github.com/ethereum/eth-xmss-vrf/issues/64)) ([26b64d1](https://github.com/ethereum/eth-xmss-vrf/commit/26b64d1d7ca52ff4bb47c5c3f730883c9b9f37b2))

## [0.2.0](https://github.com/ethereum/eth-xmss-vrf/compare/v0.1.0...v0.2.0) (2026-12-27)


### ⚠ BREAKING CHANGES

* remove PROTOCOL_VERSION and exv_abi_1 ([#49](https://github.com/ethereum/eth-xmss-vrf/issues/49))
* add zero-copy verify_bytes and unify verification API ([#28](https://github.com/ethereum/eth-xmss-vrf/issues/28))
* simplify SecretKey::from_seed API across library and bindings ([#31](https://github.com/ethereum/eth-xmss-vrf/issues/31))
* remove OS-RNG generate constructors from library and bindings ([#30](https://github.com/ethereum/eth-xmss-vrf/issues/30))
* port leanVRF and rename crate and bindings to eth-xmss-vrf ([#9](https://github.com/ethereum/eth-xmss-vrf/issues/9))

### Features

* add generate_pruned, unify GPU errors, and add keygen CLI ([24ad42c](https://github.com/ethereum/eth-xmss-vrf/commit/24ad42c314f9308b43e652b805c8cbac5bc4dce8))
* add zero-copy verify_bytes and unify verification API ([#28](https://github.com/ethereum/eth-xmss-vrf/issues/28)) ([9ae1e03](https://github.com/ethereum/eth-xmss-vrf/commit/9ae1e0331cb15870eddbfee418c7db075f07fed3))
* **formal:** add Lean 4 specification, correctness proof, and KAT checker for leanVRF ([#16](https://github.com/ethereum/eth-xmss-vrf/issues/16)) ([215da0a](https://github.com/ethereum/eth-xmss-vrf/commit/215da0a739865da4b961beb9b1c9ddf3eea1d7d8))
* **formal:** end-to-end Lean 4 / Kraken verification of leanVRF verifier assembly (x86-64 & AArch64) ([#26](https://github.com/ethereum/eth-xmss-vrf/issues/26)) ([6fcf29c](https://github.com/ethereum/eth-xmss-vrf/commit/6fcf29ce72047e1e12586c129e26a2a5278b5647))
* **formal:** port Lean 4 assembly proofs and link ethereum/lean-xmss-specs ([038d57c](https://github.com/ethereum/eth-xmss-vrf/commit/038d57c615be6ba695c97c354c4dbb1479f89f4e))
* **formal:** prove Spec.Schemes.LeanXmss.verify equivalent to ethereum/lean-xmss-specs ([#12](https://github.com/ethereum/eth-xmss-vrf/issues/12)) ([e778596](https://github.com/ethereum/eth-xmss-vrf/commit/e77859645aa2c456e852650dc653ca96cd39e7e8))
* **formal:** regenerate leanVRF assembly from src/vrf and port Lean 4 proofs ([#39](https://github.com/ethereum/eth-xmss-vrf/issues/39)) ([75d64fa](https://github.com/ethereum/eth-xmss-vrf/commit/75d64fa40b797e43c7ca7fb31b8bb681e349884c))
* **formal:** regenerate leanXMSS assembly from src/xmss and port Lean 4 proofs ([#33](https://github.com/ethereum/eth-xmss-vrf/issues/33)) ([d5fe124](https://github.com/ethereum/eth-xmss-vrf/commit/d5fe124ecb91b61832a4ffbcc971b3a76cda06ce))
* **formal:** unify formal/ into single Lake package with lake comparator ([#13](https://github.com/ethereum/eth-xmss-vrf/issues/13)) ([4881b57](https://github.com/ethereum/eth-xmss-vrf/commit/4881b573d3a851148d766818ae3e712d2e3aa627))
* parallelize CPU Tree::build and add optional wgpu GPU keygen ([89a8571](https://github.com/ethereum/eth-xmss-vrf/commit/89a8571540c8208e5e9c7758b479fbdca4038fab))
* port leanVRF and rename crate and bindings to eth-xmss-vrf ([#9](https://github.com/ethereum/eth-xmss-vrf/issues/9)) ([fc5f2d2](https://github.com/ethereum/eth-xmss-vrf/commit/fc5f2d29fa60bbc4c35705c2325a022fd928e514))
* port leanXMSS signature scheme, proved Linux assembly, and bindings from leanVM ([d87a887](https://github.com/ethereum/eth-xmss-vrf/commit/d87a887d41c0d81c44db0819029d4404708c0631))
* zero-dependency no_std verification with scalar Keccak ([#27](https://github.com/ethereum/eth-xmss-vrf/issues/27)) ([35c5041](https://github.com/ethereum/eth-xmss-vrf/commit/35c50419b9533fa169ec78f3b16e438054739abc))


### Bug Fixes

* **ci:** remove root .cargo/config.toml target-cpu=native ([9a0c90d](https://github.com/ethereum/eth-xmss-vrf/commit/9a0c90d3c6c5e23caf92b509efa5e9f34b855949))
* **formal:** harden ELF64 bounds, Arm alignment/statements, and CI ELF checks ([#24](https://github.com/ethereum/eth-xmss-vrf/issues/24)) ([c044822](https://github.com/ethereum/eth-xmss-vrf/commit/c04482295de134c61e14c3d9db480ff6a81a01a2))
* harden GPU keygen, Go key ownership, CLI writes, and formal/build scripts ([#38](https://github.com/ethereum/eth-xmss-vrf/issues/38)) ([ee546db](https://github.com/ethereum/eth-xmss-vrf/commit/ee546db514fc6946779f96356b4c81ec67f357eb))
* **nim:** use lowercase passl pragma for Nim 2.4 styleCheck ([26bcf42](https://github.com/ethereum/eth-xmss-vrf/commit/26bcf42f834fe89b2eabb13dfc2db9a8484ff2b8))


### Code Refactoring

* remove OS-RNG generate constructors from library and bindings ([#30](https://github.com/ethereum/eth-xmss-vrf/issues/30)) ([0a65145](https://github.com/ethereum/eth-xmss-vrf/commit/0a6514577d8455135ec83e4f47cca5e5e1401a2c))
* remove PROTOCOL_VERSION and exv_abi_1 ([#49](https://github.com/ethereum/eth-xmss-vrf/issues/49)) ([60734e0](https://github.com/ethereum/eth-xmss-vrf/commit/60734e01f07b51037ea51d7278ff26bfa891fb99))
* simplify SecretKey::from_seed API across library and bindings ([#31](https://github.com/ethereum/eth-xmss-vrf/issues/31)) ([5f68ee1](https://github.com/ethereum/eth-xmss-vrf/commit/5f68ee14bd36be45d0f48c5dd098ce268358006a))

## Changelog

All notable changes to this project will be documented in this file.
