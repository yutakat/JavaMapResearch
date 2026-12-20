package io.github.maps.disk;

import io.github.maps.dataset.Dataset;
import io.github.maps.dataset.KeyType;
import io.github.maps.impl.hope.HopeEncoder;
import io.github.maps.impl.hybridart.HybridArtConfig;
import io.github.maps.impl.hybridart.HybridArtDiskMap;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;
import java.util.TreeMap;

import static org.junit.jupiter.api.Assertions.*;

class HopeDiskCompressionTest {

    @Test
    void hopeEncoderBinarySerializationRoundTrip() {
        Dataset ds = Dataset.generate(KeyType.URL, 1024);
        String[] sample = Arrays.copyOf(ds.presentKeys, ds.size, String[].class);

        for (HopeEncoder.Mode mode : HopeEncoder.Mode.values()) {
            for (boolean universal : new boolean[]{false, true}) {
                HopeEncoder orig = HopeEncoder.train(sample, sample.length, mode, universal);
                byte[] serialized = orig.toBytes();
                HopeEncoder restored = HopeEncoder.fromBytes(serialized);

                assertEquals(orig.mode(), restored.mode());
                assertEquals(orig.isAllFastAscii(), restored.isAllFastAscii());
                assertEquals(orig.symbolCount(), restored.symbolCount());

                for (int i = 0; i < 128; i++) {
                    byte[] e1 = orig.encodeToNewArray(sample[i]);
                    byte[] e2 = restored.encodeToNewArray(sample[i]);
                    assertArrayEquals(e1, e2);
                    assertEquals(sample[i], restored.decode(e2, e2.length));
                }

                if (universal) {
                    // Must encode an ASCII string containing characters unseen in URL sample (e.g. '~', '!', '@', '^')
                    String unseen = "https://new-host!@#^~[]{}|?&=test";
                    byte[] enc = restored.encodeToNewArray(unseen);
                    assertEquals(unseen, restored.decode(enc, enc.length));
                } else {
                    // Character '~' never appears in Dataset.URL -> guaranteed ENCODE_ABSENT miss
                    byte[] buf = new byte[512];
                    assertEquals(Codec.ENCODE_ABSENT,
                            Codecs.hope(restored).tryEncodeInto("https://~unseen~", buf));
                }
            }
        }
    }

    @ParameterizedTest
    @EnumSource(DiskMapVariant.class)
    void hopeCompressedUrlKeysWorkPersistAndReopenAcrossAllDiskVariants(
            DiskMapVariant variant, @TempDir Path tempDir) {
        Dataset ds = Dataset.generate(KeyType.URL, 1024);
        String[] keys = Arrays.copyOf(ds.presentKeys, ds.size, String[].class);

        for (HopeEncoder.Mode mode : HopeEncoder.Mode.values()) {
            Path dbFile = tempDir.resolve(variant + "-" + mode + ".db");
            Path dictFile = tempDir.resolve(variant + "-" + mode + ".dict");

            HopeStringCodec codec = HopeStringCodec.train(keys, keys.length, mode, true);
            codec.saveTo(dictFile);

            TreeMap<String, Integer> ref = new TreeMap<>();
            try (DiskMap<String, Integer> map = variant.open(
                    dbFile, codec, Codecs.int32(), 4096, 128, StorageMode.FILE_CHANNEL)) {
                for (int i = 0; i < keys.length; i++) {
                    assertNull(map.put(keys[i], i));
                    ref.put(keys[i], i);
                }
                // Insert a brand-new URL with characters unseen in training sample (universalAscii = true)
                String novel = "https://api.cloud-platform.example.com/v2/novel!@~key";
                assertNull(map.put(novel, 999999));
                ref.put(novel, 999999);

                // Delete every 5th key
                for (int i = 0; i < keys.length; i += 5) {
                    assertEquals(ref.remove(keys[i]), map.remove(keys[i]));
                }
                map.sync();
            }

            // Reopen with deserialized HOPE dictionary and verify exact order, lookups, misses & range scan
            HopeStringCodec reloadedCodec = HopeStringCodec.loadFrom(dictFile);
            try (DiskMap<String, Integer> reopened = variant.open(
                    dbFile, reloadedCodec, Codecs.int32(), 4096, 128, StorageMode.MMAP)) {
                assertEquals(ref.size(), reopened.size());
                for (var e : ref.entrySet()) {
                    assertEquals(e.getValue(), reopened.get(e.getKey()));
                    assertTrue(reopened.containsKey(e.getKey()));
                }
                for (int i = 0; i < 64; i++) {
                    assertNull(reopened.get(ds.missingKeys[i]));
                    assertFalse(reopened.containsKey(ds.missingKeys[i]));
                }

                // Exact sorted order check
                List<String> actualOrder = new ArrayList<>();
                reopened.forEach((k, v) -> {
                    assertEquals(ref.get(k), v);
                    actualOrder.add(k);
                });
                assertEquals(new ArrayList<>(ref.keySet()), actualOrder);

                // Range scan check
                String from = actualOrder.get(100);
                String to = actualOrder.get(250);
                List<String> rangeActual = new ArrayList<>();
                reopened.scanRange(from, to, (k, v) -> rangeActual.add(k));
                assertEquals(actualOrder.subList(100, 250), rangeActual);
            }
        }
    }

    @Test
    void hopeAlmDramaticallyCompressesUrlFootprintOnDisk(@TempDir Path tempDir) {
        Dataset ds = Dataset.generate(KeyType.URL, 4096);
        String[] keys = Arrays.copyOf(ds.presentKeys, ds.size, String[].class);
        HopeStringCodec almCodec = HopeStringCodec.train(keys, keys.length, HopeEncoder.Mode.ALM, true);

        for (DiskMapVariant variant : DiskMapVariant.values()) {
            long rawPages;
            try (DiskMap<String, Integer> raw = variant.open(
                    tempDir.resolve(variant + "-raw.db"), Codecs.utf8String(), Codecs.int32(),
                    4096, 512, StorageMode.FILE_CHANNEL)) {
                for (int i = 0; i < keys.length; i++) {
                    raw.put(keys[i], i);
                }
                raw.sync();
                rawPages = raw.pageCount();
            }

            long hopePages;
            try (DiskMap<String, Integer> compressed = variant.open(
                    tempDir.resolve(variant + "-hope.db"), almCodec, Codecs.int32(),
                    4096, 512, StorageMode.FILE_CHANNEL)) {
                for (int i = 0; i < keys.length; i++) {
                    compressed.put(keys[i], i);
                }
                compressed.sync();
                hopePages = compressed.pageCount();
            }

            assertTrue(hopePages < rawPages,
                    "Expected HOPE_ALM pages (" + hopePages + ") < raw UTF-8 pages (" + rawPages
                            + ") for " + variant);
        }
    }

    @ParameterizedTest
    @EnumSource(HopeEncoder.Mode.class)
    void hybridArtSuffixOnlyHopePersistReopenMismatchGuardAndFuzz(
            HopeEncoder.Mode mode, @TempDir Path tempDir) throws Exception {
        Dataset ds = Dataset.generate(KeyType.URL, 2048);
        String[] keys = Arrays.copyOf(ds.presentKeys, ds.size, String[].class);

        HopeEncoder suffixEnc = HopeEncoder.trainSuffixes(keys, keys.length, mode, true);
        Path dbFile = tempDir.resolve("hybrid-suf-hope-" + mode + ".har");
        Path dictFile = tempDir.resolve("hybrid-suf-hope-" + mode + ".dict");
        Files.write(dictFile, suffixEnc.toBytes());

        HybridArtConfig cfg = new HybridArtConfig(4096, 16, StorageMode.FILE_CHANNEL, suffixEnc);
        TreeMap<String, Integer> ref = new TreeMap<>();

        try (HybridArtDiskMap<String, Integer> map = HybridArtDiskMap.open(
                dbFile, Codecs.utf8String(), Codecs.int32(), cfg)) {
            for (int i = 0; i < keys.length; i++) {
                assertNull(map.put(keys[i], i));
                ref.put(keys[i], i);
            }
            // Insert unseen ASCII chars in suffix (universalAscii = true)
            String novel = "https://api.cloud-platform.example.com/v2/organizations/enterprise-acme/workspaces/prod-us-east/documents/novel!@~key";
            assertNull(map.put(novel, 777777));
            ref.put(novel, 777777);

            // Delete every 4th key
            for (int i = 0; i < keys.length; i += 4) {
                assertEquals(ref.remove(keys[i]), map.remove(keys[i]));
            }
            map.engine().verifyInvariants();
            map.sync();
        }

        // Opening a suffix-HOPE DB WITHOUT suffixEncoder must fail fast!
        assertThrows(IllegalStateException.class, () ->
                HybridArtDiskMap.open(dbFile, Codecs.utf8String(), Codecs.int32(),
                        HybridArtConfig.defaults().withStorageMode(StorageMode.FILE_CHANNEL)));

        // Reopen with deserialized suffixEncoder via MMAP and verify exact contents + range scan
        HopeEncoder reloadedEnc = HopeEncoder.fromBytes(Files.readAllBytes(dictFile));
        HybridArtConfig reopenCfg = new HybridArtConfig(4096, 16, StorageMode.MMAP, reloadedEnc);
        try (HybridArtDiskMap<String, Integer> reopened = HybridArtDiskMap.open(
                dbFile, Codecs.utf8String(), Codecs.int32(), reopenCfg)) {
            reopened.engine().verifyInvariants();
            assertEquals(ref.size(), reopened.size());
            for (var e : ref.entrySet()) {
                assertEquals(e.getValue(), reopened.get(e.getKey()));
            }
            for (int i = 0; i < 64; i++) {
                assertNull(reopened.get(ds.missingKeys[i]));
            }
            List<String> actual = new ArrayList<>();
            reopened.forEach((k, v) -> {
                assertEquals(ref.get(k), v);
                actual.add(k);
            });
            assertEquals(new ArrayList<>(ref.keySet()), actual);

            // Range scan check
            String from = actual.get(200);
            String to = actual.get(350);
            List<String> rangeActual = new ArrayList<>();
            reopened.scanRange(from, to, (k, v) -> rangeActual.add(k));
            assertEquals(actual.subList(200, 350), rangeActual);

            // Randomized fuzz mutations + periodic invariant verification under 16-frame pool
            Random rng = new Random(123456L + mode.ordinal());
            for (int op = 0; op < 2000; op++) {
                String k = keys[rng.nextInt(keys.length)];
                int roll = rng.nextInt(100);
                if (roll < 45) {
                    assertEquals(ref.put(k, op), reopened.put(k, op));
                } else if (roll < 75) {
                    assertEquals(ref.remove(k), reopened.remove(k));
                } else {
                    assertEquals(ref.get(k), reopened.get(k));
                }
            }
            reopened.engine().verifyInvariants();
            assertEquals(ref, reopened);
        }
    }
}
