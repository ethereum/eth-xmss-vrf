package org.ethereum.ethxmssvrf;

import static org.junit.jupiter.api.Assertions.*;

import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.HexFormat;
import java.util.List;
import org.junit.jupiter.api.Test;

final class EthXmssVrfTest {
    private static byte[] filled(int len, byte value) {
        byte[] out = new byte[len];
        Arrays.fill(out, value);
        return out;
    }

    @Test
    void xmssSignsAndVerifiesAcrossRange() {
        byte[] seed = filled(EthXmssVrf.SEED_LENGTH, (byte) 7);
        byte[] message = filled(EthXmssVrf.XMSS_MESSAGE_LENGTH, (byte) 0x42);
        byte[] other = filled(EthXmssVrf.XMSS_MESSAGE_LENGTH, (byte) 0x43);

        assertThrows(EthXmssVrfException.class, () -> XmssSecretKey.fromSeed(seed, 33));
        assertThrows(IllegalArgumentException.class, () -> XmssSecretKey.fromSeed(seed, -1));
        assertThrows(IllegalArgumentException.class, () -> XmssSecretKey.fromSeed(new byte[31], 3));
        assertThrows(IllegalArgumentException.class, () -> VrfSecretKey.fromSeed(new byte[31], 0, 10));

        try (XmssSecretKey key = XmssSecretKey.fromSeed(seed, 3)) {
            assertEquals(new XmssSecretKey.LeafRange(0L, 7L), key.leafIndices());
            assertEquals(0L, key.firstLeafIndex());
            assertEquals(7L, key.lastLeafIndex());
            assertArrayEquals(seed, key.toBytes());

            byte[] pk = key.publicKey();
            assertEquals(EthXmssVrf.XMSS_PUBLIC_KEY_LENGTH, pk.length);

            assertThrows(EthXmssVrfException.class, () -> key.prepareSubtree(8));
            assertThrows(IllegalArgumentException.class, () -> key.prepareSubtree(-1));
            assertThrows(IllegalArgumentException.class, () -> key.prepareSubtree(1L << 32));
            key.prepareSubtree(5);
            key.prepareSubtree(5);

            assertThrows(EthXmssVrfException.class, () -> key.sign(message, 8));

            byte[] sig = key.sign(message, 5);
            assertEquals(EthXmssVrf.XMSS_SIGNATURE_LENGTH, sig.length);
            assertEquals(5, ByteBuffer.wrap(sig, 0, 4).getInt());

            assertTrue(EthXmssVrf.xmssVerify(pk, message, sig));
            assertFalse(EthXmssVrf.xmssVerify(pk, other, sig));
            assertThrows(IllegalArgumentException.class, () -> EthXmssVrf.xmssVerify(new byte[10], message, sig));
            assertThrows(IllegalArgumentException.class, () -> EthXmssVrf.xmssVerify(pk, new byte[10], sig));
            assertThrows(IllegalArgumentException.class, () -> EthXmssVrf.xmssVerify(pk, message, new byte[10]));

            byte[] moved = sig.clone();
            ByteBuffer.wrap(moved, 0, 4).putInt(6);
            assertFalse(EthXmssVrf.xmssVerify(pk, message, moved));

            byte[] cache = key.cacheToBytes();
            XmssSecretKey loaded = XmssSecretKey.fromCacheBytes(seed, pk, cache);
            try {
                assertArrayEquals(pk, loaded.publicKey());
                loaded.prepareSubtree(5);
                assertArrayEquals(sig, loaded.sign(message, 5));
            } finally {
                loaded.close();
            }
            assertThrows(IllegalStateException.class, () -> loaded.prepareSubtree(0));
            assertThrows(EthXmssVrfException.class, () -> XmssSecretKey.fromCacheBytes(seed, pk, Arrays.copyOfRange(cache, 1, cache.length)));
        }
    }

    @Test
    void vrfProvesVerifiesAndReloadsCache() {
        byte[] seed = filled(EthXmssVrf.SEED_LENGTH, (byte) 9);
        byte[] expectedRoot = HexFormat.of().parseHex(
            "7ceb04e3aeec914e9a1b97242e35cd77040a0585a85e44e87aaf217fe81494d340caab218024afca");

        assertThrows(EthXmssVrfException.class, () -> VrfSecretKey.fromSeed(seed, 5, 4));
        assertThrows(IllegalArgumentException.class, () -> VrfSecretKey.fromSeed(seed, -1, 10));

        try (VrfSecretKey key = VrfSecretKey.fromSeed(seed, 100, 199)) {
            assertEquals(new VrfSecretKey.SlotRange(100L, 199L), key.slots());
            assertEquals(100L, key.firstSlot());
            assertEquals(199L, key.lastSlot());
            assertArrayEquals(seed, key.toBytes());

            byte[] pk = key.publicKey();
            assertArrayEquals(expectedRoot, pk);

            assertThrows(EthXmssVrfException.class, () -> key.prove(99));
            assertThrows(EthXmssVrfException.class, () -> key.prove(200));

            byte[] proof = key.prove(150);
            assertEquals(EthXmssVrf.VRF_PROOF_LENGTH, proof.length);
            assertTrue(EthXmssVrf.vrfVerify(pk, 150L, proof));
            assertFalse(EthXmssVrf.vrfVerify(pk, 151L, proof));
            assertFalse(EthXmssVrf.vrfVerify(pk, 150L + (1L << 32), proof));
            assertThrows(IllegalArgumentException.class, () -> EthXmssVrf.vrfVerify(new byte[10], 150L, proof));
            assertThrows(IllegalArgumentException.class, () -> EthXmssVrf.vrfVerify(pk, 150L, new byte[10]));

            byte[] cache = key.cacheToBytes();
            try (VrfSecretKey loaded = VrfSecretKey.fromCacheBytes(seed, pk, cache)) {
                assertArrayEquals(pk, loaded.publicKey());
                assertArrayEquals(proof, loaded.prove(150));
            }
            assertThrows(EthXmssVrfException.class, () -> VrfSecretKey.fromCacheBytes(seed, pk, Arrays.copyOfRange(cache, 1, cache.length)));
        }
    }

    @Test
    void xmssKnownAnswerAndRejectVectors() throws IOException {
        Path fixtures = Path.of("..", "..", "tests", "lean_xmss");
        String[] parts = Files.readString(fixtures.resolve("known_answer.hex")).trim().split("\\s+");
        byte[] pk = HexFormat.of().parseHex(parts[0]);
        byte[] sig = HexFormat.of().parseHex(parts[1]);
        byte[] msg = new byte[40];
        for (int i = 0; i < 40; i++) {
            msg[i] = (byte) ((7 * i + 3) % 256);
        }
        assertTrue(EthXmssVrf.xmssVerify(pk, msg, sig));

        List<String> lines = Files.readAllLines(fixtures.resolve("known_answer_rejects.hex"));
        assertEquals(11, lines.size());
        for (String line : lines) {
            int sp = line.indexOf(' ');
            String name = line.substring(0, sp);
            byte[] raw = HexFormat.of().parseHex(line.substring(sp + 1).replaceAll("\\s+", ""));
            byte[] rpk = Arrays.copyOfRange(raw, 0, 40);
            byte[] rmsg = Arrays.copyOfRange(raw, 40, 80);
            byte[] rsig = Arrays.copyOfRange(raw, 80, raw.length);
            assertFalse(EthXmssVrf.xmssVerify(rpk, rmsg, rsig), "reject vector verified: " + name);
        }
    }

    @Test
    void vrfKnownAnswersAndRejectVectors() throws IOException {
        Path fixtures = Path.of("..", "..", "tests", "lean_vrf");
        List<String> validLines = Files.readAllLines(fixtures.resolve("known_answer.hex"));
        assertEquals(4, validLines.size());
        for (String line : validLines) {
            String[] p = line.trim().split("\\s+");
            String name = p[0];
            byte[] seed = HexFormat.of().parseHex(p[1]);
            long first = Long.parseUnsignedLong(p[2]);
            long last = Long.parseUnsignedLong(p[3]);
            long slot = Long.parseUnsignedLong(p[4]);
            byte[] expectedPk = HexFormat.of().parseHex(p[5]);
            byte[] expectedProof = HexFormat.of().parseHex(p[6]);

            try (VrfSecretKey key = VrfSecretKey.fromSeed(seed, first, last)) {
                assertArrayEquals(expectedPk, key.publicKey(), name);
                assertEquals(new VrfSecretKey.SlotRange(first, last), key.slots(), name);
                byte[] proof = key.prove(slot);
                assertArrayEquals(expectedProof, proof, name);
                assertTrue(EthXmssVrf.vrfVerify(expectedPk, slot, proof), name);

                try (VrfSecretKey loaded = VrfSecretKey.fromCacheBytes(seed, expectedPk, key.cacheToBytes())) {
                    assertArrayEquals(expectedProof, loaded.prove(slot), name);
                }
            }
        }

        List<String> rejectLines = Files.readAllLines(fixtures.resolve("known_answer_rejects.hex"));
        assertEquals(11, rejectLines.size());
        for (String line : rejectLines) {
            String[] p = line.trim().split("\\s+");
            String name = p[0];
            byte[] pk = HexFormat.of().parseHex(p[1]);
            long slot = Long.parseUnsignedLong(p[2]);
            byte[] proof = HexFormat.of().parseHex(p[3]);
            assertFalse(EthXmssVrf.vrfVerify(pk, slot, proof), "VRF reject vector verified: " + name);
        }
    }
}
