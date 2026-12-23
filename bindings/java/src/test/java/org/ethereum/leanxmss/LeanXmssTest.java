package org.ethereum.leanxmss;

import static org.junit.jupiter.api.Assertions.*;

import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.HexFormat;
import java.util.List;
import org.junit.jupiter.api.Test;

final class LeanXmssTest {
    private static byte[] filled(int len, byte value) {
        byte[] out = new byte[len];
        Arrays.fill(out, value);
        return out;
    }

    @Test
    void signsAndVerifiesAcrossRange() {
        byte[] seed = filled(LeanXmss.SEED_LENGTH, (byte) 7);
        byte[] message = filled(LeanXmss.MESSAGE_LENGTH, (byte) 0x42);
        byte[] other = filled(LeanXmss.MESSAGE_LENGTH, (byte) 0x43);

        assertThrows(LeanXmssException.class, () -> SecretKey.fromSeedPruned(seed, 33));
        assertThrows(IllegalArgumentException.class, () -> SecretKey.fromSeedPruned(seed, -1));
        assertThrows(IllegalArgumentException.class, () -> SecretKey.fromSeed(new byte[31]));
        assertThrows(IllegalArgumentException.class, () -> SecretKey.fromBytes(new byte[31]));

        try (SecretKey key = SecretKey.fromSeedPruned(seed, 3)) {
            assertEquals(new SecretKey.LeafRange(0L, 7L), key.leafIndices());
            assertEquals(0L, key.firstLeafIndex());
            assertEquals(7L, key.lastLeafIndex());
            assertArrayEquals(seed, key.toBytes());

            byte[] pk = key.publicKey();
            assertEquals(LeanXmss.PUBLIC_KEY_LENGTH, pk.length);

            assertThrows(LeanXmssException.class, () -> key.sign(message, 8));

            byte[] sig = key.sign(message, 5);
            assertEquals(LeanXmss.SIGNATURE_LENGTH, sig.length);
            assertEquals(5, ByteBuffer.wrap(sig, 0, 4).getInt());

            assertTrue(LeanXmss.verify(pk, message, sig));
            assertFalse(LeanXmss.verify(pk, other, sig));
            assertThrows(IllegalArgumentException.class, () -> LeanXmss.verify(new byte[10], message, sig));
            assertThrows(IllegalArgumentException.class, () -> LeanXmss.verify(pk, new byte[10], sig));
            assertThrows(IllegalArgumentException.class, () -> LeanXmss.verify(pk, message, new byte[10]));

            byte[] moved = sig.clone();
            ByteBuffer.wrap(moved, 0, 4).putInt(6);
            assertFalse(LeanXmss.verify(pk, message, moved));

            byte[] cache = key.cacheToBytes();
            try (SecretKey loaded = SecretKey.fromCacheBytes(seed, pk, cache)) {
                assertArrayEquals(pk, loaded.publicKey());
                assertArrayEquals(sig, loaded.sign(message, 5));
            }
            assertThrows(LeanXmssException.class, () -> SecretKey.fromCacheBytes(seed, pk, Arrays.copyOfRange(cache, 1, cache.length)));
        }
        assertTrue(LeanXmss.protocolVersion() >= 1);
    }

    @Test
    void knownAnswerAndRejectVectors() throws IOException {
        Path fixtures = Path.of("..", "..", "tests", "lean_xmss");
        String[] parts = Files.readString(fixtures.resolve("known_answer.hex")).trim().split("\\s+");
        byte[] pk = HexFormat.of().parseHex(parts[0]);
        byte[] sig = HexFormat.of().parseHex(parts[1]);
        byte[] msg = new byte[40];
        for (int i = 0; i < 40; i++) {
            msg[i] = (byte) ((7 * i + 3) % 256);
        }
        assertTrue(LeanXmss.verify(pk, msg, sig));

        List<String> lines = Files.readAllLines(fixtures.resolve("known_answer_rejects.hex"));
        assertEquals(11, lines.size());
        for (String line : lines) {
            int sp = line.indexOf(' ');
            String name = line.substring(0, sp);
            byte[] raw = HexFormat.of().parseHex(line.substring(sp + 1).replaceAll("\\s+", ""));
            byte[] rpk = Arrays.copyOfRange(raw, 0, 40);
            byte[] rmsg = Arrays.copyOfRange(raw, 40, 80);
            byte[] rsig = Arrays.copyOfRange(raw, 80, raw.length);
            assertFalse(LeanXmss.verify(rpk, rmsg, rsig), "reject vector verified: " + name);
        }
    }
}
