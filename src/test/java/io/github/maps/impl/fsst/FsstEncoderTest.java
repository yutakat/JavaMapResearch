package io.github.maps.impl.fsst;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import org.junit.jupiter.api.Test;

import java.nio.charset.StandardCharsets;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Exhaustive lossless round-trip, edge-case ({@code 0xFF} escape, odd/even 12-bit tails, UTF-8),
 * zero-allocation {@code matchesEncoded} verification, and compression ratio tests for
 * {@link FsstEncoder} (FSST8) and {@link Fsst12Encoder} (FSST12).
 */
class FsstEncoderTest {

    @Test
    void fsst8AndFsst12BinaryAndUtf8EdgeCases() {
        byte[][] edgeSamples = {
                new byte[0],
                new byte[]{0},
                new byte[]{(byte) 0xFF},
                new byte[]{(byte) 0xFF, (byte) 0xFF, (byte) 0xFF, 0, 1, (byte) 0xFE, (byte) 0xFF},
                "a".getBytes(StandardCharsets.UTF_8),
                "ab".getBytes(StandardCharsets.UTF_8),
                "https://api.example.com/v1/users/12345".getBytes(StandardCharsets.UTF_8),
                "日本語キーテスト🚀🔥".getBytes(StandardCharsets.UTF_8)
        };

        // Include all 256 byte values in training + test inputs
        byte[] all256 = new byte[256];
        for (int i = 0; i < 256; i++) all256[i] = (byte) i;
        byte[][] allSamples = new byte[edgeSamples.length + 1][];
        System.arraycopy(edgeSamples, 0, allSamples, 0, edgeSamples.length);
        allSamples[edgeSamples.length] = all256;

        FsstEncoder fsst8 = FsstEncoder.trainFromSamples(allSamples, allSamples.length);
        Fsst12Encoder fsst12 = Fsst12Encoder.trainFromSamples(allSamples, allSamples.length);

        for (byte[] sample : allSamples) {
            byte[] enc8 = fsst8.encodeBytes(sample);
            assertArrayEquals(sample, fsst8.decodeBytes(enc8));
            assertTrue(fsst8.decoder().matchesEncodedBytes(sample, enc8, 0, enc8.length));

            byte[] enc12 = fsst12.encodeBytes(sample);
            assertArrayEquals(sample, fsst12.decodeBytes(enc12));
            assertTrue(fsst12.decoder().matchesEncodedBytes(sample, enc12, 0, enc12.length));
            // Verify zero-header code-count invariant (byteLen % 3 != 1)
            assertNotEquals(1, enc12.length % 3);
        }

        // Also test unseen random binary inputs against trained dictionaries
        Random rng = new Random(0xF557_0001L);
        for (int i = 0; i < 500; i++) {
            byte[] raw = new byte[rng.nextInt(64)];
            rng.nextBytes(raw);
            byte[] enc8 = fsst8.encodeBytes(raw);
            assertArrayEquals(raw, fsst8.decodeBytes(enc8));
            assertTrue(fsst8.decoder().matchesEncodedBytes(raw, enc8, 0, enc8.length));

            byte[] enc12 = fsst12.encodeBytes(raw);
            assertArrayEquals(raw, fsst12.decodeBytes(enc12));
            assertTrue(fsst12.decoder().matchesEncodedBytes(raw, enc12, 0, enc12.length));
        }
    }

    @Test
    void fsst8AndFsst12RoundTripMatchesAndCompressionOnAllStringDatasets() {
        KeyType[] types = {KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL};
        for (KeyType kt : types) {
            Dataset ds = Dataset.generate(kt, 4096);
            String[] keys = new String[ds.presentKeys.length];
            long rawTotal = 0;
            for (int i = 0; i < keys.length; i++) {
                keys[i] = (String) ds.presentKeys[i];
                rawTotal += keys[i].length();
            }

            FsstEncoder fsst8 = FsstEncoder.trainFromStrings(keys, keys.length, true);
            Fsst12Encoder fsst12 = Fsst12Encoder.trainFromStrings(keys, keys.length, true);

            long enc8Total = 0;
            long enc12Total = 0;
            for (int i = 0; i < keys.length; i++) {
                String k = keys[i];
                byte[] e8 = fsst8.encodeString(k, true);
                enc8Total += e8.length;
                assertEquals(k, fsst8.decodeString(e8, true));
                assertTrue(fsst8.decoder().matchesEncodedFastAscii(k, e8, 0, e8.length));

                byte[] e12 = fsst12.encodeString(k, true);
                enc12Total += e12.length;
                assertEquals(k, fsst12.decodeString(e12, true));
                assertTrue(fsst12.decoder().matchesEncodedFastAscii(k, e12, 0, e12.length));

                // Negative checks: mutated char, prefix, and suffix must NOT match
                if ((i & 15) == 0 && k.length() > 2) {
                    String mutated = k.substring(0, k.length() / 2)
                            + (k.charAt(k.length() / 2) == 'a' ? 'b' : 'a')
                            + k.substring(k.length() / 2 + 1);
                    String shorter = k.substring(0, k.length() - 1);
                    String longer = k + "z";
                    assertFalse(fsst8.decoder().matchesEncodedFastAscii(mutated, e8, 0, e8.length));
                    assertFalse(fsst8.decoder().matchesEncodedFastAscii(shorter, e8, 0, e8.length));
                    assertFalse(fsst8.decoder().matchesEncodedFastAscii(longer, e8, 0, e8.length));

                    assertFalse(fsst12.decoder().matchesEncodedFastAscii(mutated, e12, 0, e12.length));
                    assertFalse(fsst12.decoder().matchesEncodedFastAscii(shorter, e12, 0, e12.length));
                    assertFalse(fsst12.decoder().matchesEncodedFastAscii(longer, e12, 0, e12.length));
                }
            }

            // Both codecs should meaningfully compress URLs and structured strings
            if (kt == KeyType.URL) {
                assertTrue(enc8Total * 2 < rawTotal,
                        "Expected >2x FSST8 compression on URL, got raw=" + rawTotal + " enc8=" + enc8Total);
                assertTrue(enc12Total * 2 < rawTotal,
                        "Expected >2x FSST12 compression on URL, got raw=" + rawTotal + " enc12=" + enc12Total);
            }
        }
    }

    @Test
    void optFsstAndOptFsst12StrictDpOptimalityAndRoundTrip() {
        KeyType[] types = {KeyType.STRING, KeyType.UUID, KeyType.SFDC_ID18, KeyType.URL};
        FsstEncoder.DpScratch scratch = new FsstEncoder.DpScratch();

        for (KeyType kt : types) {
            Dataset ds = Dataset.generate(kt, 4096);
            String[] keys = new String[ds.presentKeys.length];
            for (int i = 0; i < keys.length; i++) {
                keys[i] = (String) ds.presentKeys[i];
            }

            FsstEncoder opt8 = FsstEncoder.trainOptFromStrings(keys, keys.length, true);
            Fsst12Encoder opt12 = Fsst12Encoder.trainOptFromStrings(keys, keys.length, true);

            long greedy8 = 0, dp8 = 0, greedy12 = 0, dp12 = 0;
            for (String k : keys) {
                // Verify strict Bellman DP optimality on identical dictionary: dpLen <= greedyLen for EVERY key!
                byte[] g8 = opt8.encodeString(k, true);
                byte[] o8 = opt8.encodeOptimalString(k, true, scratch);
                assertTrue(o8.length <= g8.length,
                        "DP8 violated optimality on " + kt + " key=" + k + " greedy=" + g8.length + " dp=" + o8.length);
                assertEquals(k, opt8.decodeString(o8, true));
                assertTrue(opt8.decoder().matchesEncodedFastAscii(k, o8, 0, o8.length));
                greedy8 += g8.length;
                dp8 += o8.length;

                byte[] g12 = opt12.encodeString(k, true);
                byte[] o12 = opt12.encodeOptimalString(k, true, scratch);
                assertTrue(o12.length <= g12.length,
                        "DP12 violated optimality on " + kt + " key=" + k + " greedy=" + g12.length + " dp=" + o12.length);
                assertEquals(k, opt12.decodeString(o12, true));
                assertTrue(opt12.decoder().matchesEncodedFastAscii(k, o12, 0, o12.length));
                greedy12 += g12.length;
                dp12 += o12.length;
            }
            assertTrue(dp8 <= greedy8);
            assertTrue(dp12 <= greedy12);
        }
    }
}
