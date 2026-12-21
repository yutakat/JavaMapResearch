package io.github.maps.impl.onpair;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.nio.charset.StandardCharsets;
import java.util.Arrays;

import static org.junit.jupiter.api.Assertions.*;

class OnPair16EncoderTest {

    @Test
    void edgeCasesBinaryNulAndUtf8RoundTrip() {
        byte[][] samples = new byte[][]{
                new byte[0],
                new byte[]{0},
                new byte[]{(byte) 0xFF},
                new byte[]{0, 0, 0, (byte) 0xFF, (byte) 0xFF, 1, 2, 3},
                "hello world! hello world! hello world!".getBytes(StandardCharsets.UTF_8),
                "日本語テスト /api/v2/users/日本語テスト".getBytes(StandardCharsets.UTF_8),
                "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".getBytes(StandardCharsets.UTF_8),
                "https://api.example.com/v2/users/1234567890?region=us-east-1".getBytes(StandardCharsets.UTF_8)
        };
        byte[][] repeated = new byte[samples.length * 8][];
        for (int i = 0; i < repeated.length; i++) {
            repeated[i] = samples[i % samples.length];
        }

        OnPair16Encoder enc = OnPair16Encoder.trainFromSamples(repeated, repeated.length, 4096, 2);
        OnPair16Encoder.Decoder dec = enc.decoder();
        assertTrue(enc.tokenCount() > 256, "Expected multi-byte merges");
        assertTrue(enc.tokenCount() <= 4096);

        for (byte[] s : samples) {
            byte[] encoded = enc.encodeBytes(s);
            assertEquals(0, encoded.length % 2, "OnPair16 encoded length must be a multiple of 2 bytes");
            assertArrayEquals(s, dec.decodeBytes(encoded, 0, encoded.length));
            assertTrue(dec.matchesEncodedBytes(s, 0, s.length, encoded, 0, encoded.length));
            if (s.length > 0) {
                byte[] mutated = Arrays.copyOf(s, s.length);
                mutated[s.length / 2] ^= 1;
                assertFalse(dec.matchesEncodedBytes(mutated, 0, mutated.length, encoded, 0, encoded.length));
            }
        }
    }

    @Test
    void allFourDatasetsRoundTripMatchAndCompact() {
        for (KeyType kt : new KeyType[]{KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL}) {
            Dataset ds = Dataset.generate(kt, 2048);
            int n = ds.presentKeys.length;
            String[] keys = new String[n];
            byte[][] raw = new byte[n][];
            int totalRaw = 0;
            for (int i = 0; i < n; i++) {
                keys[i] = (String) ds.presentKeys[i];
                raw[i] = keys[i].getBytes(StandardCharsets.UTF_8);
                totalRaw += raw[i].length;
            }
            int[] rawOff = new int[n + 1];
            byte[] rawArena = new byte[totalRaw];
            int pos = 0;
            for (int i = 0; i < n; i++) {
                rawOff[i] = pos;
                System.arraycopy(raw[i], 0, rawArena, pos, raw[i].length);
                pos += raw[i].length;
            }
            rawOff[n] = pos;

            OnPair16Encoder enc = OnPair16Encoder.trainFromRawArena(
                    rawArena, rawOff, n, OnPair16Encoder.MAX_TOKENS, 3, totalRaw);
            OnPair16Encoder.Decoder dec = enc.decoder();

            int[] encOff = new int[n + 1];
            byte[] encBuf = new byte[totalRaw * 2 + 64];
            int ePos = 0;
            for (int i = 0; i < n; i++) {
                encOff[i] = ePos;
                ePos += enc.encodeInto(rawArena, rawOff[i], raw[i].length, encBuf, ePos);
            }
            encOff[n] = ePos;
            byte[] encExact = Arrays.copyOf(encBuf, ePos);

            // Verify before compaction
            byte[] scratch = new byte[512];
            for (int i = 0; i < n; i++) {
                String decoded = dec.decodeWithPrefix(null, 0, 0, encExact, encOff[i], encOff[i + 1], scratch, true);
                assertEquals(keys[i], decoded, "Mismatch before compaction on " + kt);
                assertTrue(dec.matchesEncodedFastAscii(keys[i], 0, encExact, encOff[i], encOff[i + 1]));
                assertFalse(dec.matchesEncodedFastAscii(keys[i] + "!", 0, encExact, encOff[i], encOff[i + 1]));
            }

            // Compact dead tokens and verify exact equivalence
            OnPair16Encoder.Decoder compacted = dec.compactForEncodedData(encExact, encExact.length);
            assertTrue(compacted.tokenCount() <= dec.tokenCount());
            for (int i = 0; i < n; i++) {
                String decoded = compacted.decodeWithPrefix(null, 0, 0, encExact, encOff[i], encOff[i + 1], scratch, true);
                assertEquals(keys[i], decoded, "Mismatch after compaction on " + kt);
                assertTrue(compacted.matchesEncodedFastAscii(keys[i], 0, encExact, encOff[i], encOff[i + 1]));
            }
            if (kt == KeyType.URL) {
                assertTrue(encExact.length < totalRaw * 0.45,
                        "Expected strong OnPair16 compression on URL, got " + encExact.length + " vs " + totalRaw);
                // Also verify unbounded OnPair (maxTokenLen=128) round-trip and stronger compression on URL
                OnPair16Encoder unbounded = OnPair16Encoder.trainFromRawArena(
                        rawArena, rawOff, n, OnPair16Encoder.MAX_TOKENS, 3, totalRaw, OnPair16Encoder.UNBOUNDED_TOKEN_LEN);
                int ePos2 = 0;
                int[] encOff2 = new int[n + 1];
                for (int i = 0; i < n; i++) {
                    encOff2[i] = ePos2;
                    ePos2 += unbounded.encodeInto(rawArena, rawOff[i], raw[i].length, encBuf, ePos2);
                }
                encOff2[n] = ePos2;
                byte[] encExact2 = Arrays.copyOf(encBuf, ePos2);
                OnPair16Encoder.Decoder dec2 = unbounded.decoder().compactForEncodedData(encExact2, encExact2.length);
                for (int i = 0; i < n; i++) {
                    assertEquals(keys[i], dec2.decodeWithPrefix(null, 0, 0, encExact2, encOff2[i], encOff2[i + 1], scratch, true));
                    assertTrue(dec2.matchesEncodedFastAscii(keys[i], 0, encExact2, encOff2[i], encOff2[i + 1]));
                }
                assertTrue(encExact2.length <= encExact.length,
                        "Expected unbounded OnPair <= OnPair16 encoded size on URL");
            }
        }
    }

    @Test
    void bellmanDpOptimalityNeverExceedsGreedyOnEveryKey() {
        for (KeyType kt : new KeyType[]{KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL}) {
            Dataset ds = Dataset.generate(kt, 2048);
            int n = ds.presentKeys.length;
            byte[][] raw = new byte[n][];
            for (int i = 0; i < n; i++) {
                raw[i] = ((String) ds.presentKeys[i]).getBytes(StandardCharsets.UTF_8);
            }
            for (int maxLen : new int[]{OnPair16Encoder.MAX_TOKEN_LEN, OnPair16Encoder.UNBOUNDED_TOKEN_LEN}) {
                OnPair16Encoder enc = OnPair16Encoder.trainFromSamples(raw, n, 8192, 3, maxLen);
                OnPair16Encoder.Decoder dec = enc.decoder();
                OnPair16Encoder.DpScratch scratch = new OnPair16Encoder.DpScratch();
                byte[] greedyBuf = new byte[1024];
                byte[] dpBuf = new byte[1024];
                long greedyTot = 0;
                long dpTot = 0;
                for (int i = 0; i < n; i++) {
                    int gLen = enc.encodeInto(raw[i], 0, raw[i].length, greedyBuf, 0);
                    int dLen = enc.encodeOptimalInto(raw[i], 0, raw[i].length, dpBuf, 0, scratch);
                    assertTrue(dLen <= gLen,
                            "DP violated Bellman optimality on " + kt + " maxLen=" + maxLen + ": " + dLen + " > " + gLen);
                    assertArrayEquals(raw[i], dec.decodeBytes(dpBuf, 0, dLen));
                    greedyTot += gLen;
                    dpTot += dLen;
                }
                assertTrue(dpTot <= greedyTot);
            }
        }
    }
}
