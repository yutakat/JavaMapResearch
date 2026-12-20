package io.github.maps.disk;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.*;

class DiskStorageLayerTest {

    @Test
    void codecsPreserveOrderAndRoundTrip() {
        Codec<Integer> intCodec = Codecs.intOrderPreserving();
        int[] ints = {Integer.MIN_VALUE, Integer.MIN_VALUE + 1, -100000, -1, 0, 1, 100000, Integer.MAX_VALUE - 1, Integer.MAX_VALUE};
        for (int i = 0; i < ints.length; i++) {
            byte[] a = intCodec.encode(ints[i]);
            assertEquals(ints[i], intCodec.decode(a));
            if (i > 0) {
                byte[] prev = intCodec.encode(ints[i - 1]);
                assertTrue(Arrays.compareUnsigned(prev, a) < 0,
                        "Expected " + ints[i - 1] + " < " + ints[i]);
            }
        }

        Codec<Long> longCodec = Codecs.longOrderPreserving();
        long[] longs = {Long.MIN_VALUE, -1L, 0L, 1L, Long.MAX_VALUE};
        for (int i = 0; i < longs.length; i++) {
            byte[] a = longCodec.encode(longs[i]);
            assertEquals(longs[i], longCodec.decode(a));
            if (i > 0) {
                byte[] prev = longCodec.encode(longs[i - 1]);
                assertTrue(Arrays.compareUnsigned(prev, a) < 0);
            }
        }

        Codec<String> strCodec = Codecs.utf8String();
        String s = "hello-日本語-🚀";
        assertEquals(s, strCodec.decode(strCodec.encode(s)));
    }

    @Test
    void slottedPageInsertUpdateDeleteAndCompaction() {
        int pageSize = 512;
        byte[] page = new byte[pageSize];
        byte[] scratch = new byte[pageSize];
        SlottedPage.init(page, SlottedPage.TYPE_LEAF);

        assertEquals(SlottedPage.TYPE_LEAF, SlottedPage.pageType(page));
        assertEquals(0, SlottedPage.slotCount(page));
        assertEquals(pageSize - SlottedPage.HEADER_SIZE, SlottedPage.contiguousFreeSpace(page));

        // Insert 10 variable-length records
        for (int i = 0; i < 10; i++) {
            byte[] payload = ("record-" + i + "-" + "x".repeat(i * 3)).getBytes(StandardCharsets.UTF_8);
            int off = SlottedPage.allocateSlotForInsert(page, i, payload.length, scratch);
            assertTrue(off >= SlottedPage.HEADER_SIZE);
            System.arraycopy(payload, 0, page, off, payload.length);
        }
        assertEquals(10, SlottedPage.slotCount(page));

        // Delete odd slots to create fragmentation
        for (int i = 9; i >= 1; i -= 2) {
            SlottedPage.deleteSlot(page, i);
        }
        assertEquals(5, SlottedPage.slotCount(page));
        assertTrue(SlottedPage.fragmentedBytes(page) > 0);

        // Grow slot 2 beyond contiguous space to force automatic compaction
        byte[] big = "B".repeat(220).getBytes(StandardCharsets.UTF_8);
        int off = SlottedPage.allocateSlotForUpdate(page, 2, big.length, scratch);
        assertTrue(off >= 0);
        System.arraycopy(big, 0, page, off, big.length);

        // Shrink slot 2 in place
        byte[] small = "tiny".getBytes(StandardCharsets.UTF_8);
        int smallOff = SlottedPage.allocateSlotForUpdate(page, 2, small.length, scratch);
        assertEquals(off, smallOff);
        System.arraycopy(small, 0, page, smallOff, small.length);
        assertTrue(SlottedPage.fragmentedBytes(page) >= big.length - small.length);

        // Explicit compact reclaims all fragmented bytes
        SlottedPage.compact(page, scratch);
        assertEquals(0, SlottedPage.fragmentedBytes(page));
        assertEquals("tiny", new String(page, SlottedPage.slotOffset(page, 2), SlottedPage.slotLength(page, 2), StandardCharsets.UTF_8));
    }

    @ParameterizedTest
    @EnumSource(StorageMode.class)
    void pageStoreReadWriteGrowTruncateAndReopen(StorageMode mode, @TempDir Path tempDir) {
        Path file = tempDir.resolve("store-" + mode + ".db");
        int pageSize = 4096;
        // Allocate 300 pages (> 256 pages = crosses MMAP 1 MiB chunk boundary!)
        int totalPages = 300;
        byte[] writeBuf = new byte[pageSize];
        byte[] readBuf = new byte[pageSize];

        try (PageStore store = PageStore.open(file, mode, pageSize)) {
            assertEquals(0, store.pageCount());
            for (int p = 0; p < totalPages; p++) {
                int id = store.allocatePage();
                assertEquals(p, id);
                Arrays.fill(writeBuf, (byte) (p * 31 + 7));
                SlottedPage.putInt(writeBuf, 0, p);
                SlottedPage.putInt(writeBuf, pageSize - 4, ~p);
                store.writePage(p, writeBuf, 0);
            }
            assertEquals(totalPages, store.pageCount());

            for (int p = totalPages - 1; p >= 0; p--) {
                store.readPage(p, readBuf, 0);
                assertEquals(p, SlottedPage.getInt(readBuf, 0));
                assertEquals(~p, SlottedPage.getInt(readBuf, pageSize - 4));
            }
            store.sync();
        }

        if (mode != StorageMode.IN_MEMORY) {
            // Reopen with same mode and verify every page
            try (PageStore reopened = PageStore.open(file, mode, pageSize)) {
                assertEquals(totalPages, reopened.pageCount());
                for (int p = 0; p < totalPages; p++) {
                    reopened.readPage(p, readBuf, 0);
                    assertEquals(p, SlottedPage.getInt(readBuf, 0));
                    assertEquals(~p, SlottedPage.getInt(readBuf, pageSize - 4));
                }
                reopened.truncate(10);
                assertEquals(10, reopened.pageCount());
                reopened.sync();
            }

            // Cross-mode interoperability: reopen FileChannel file with Mmap and vice versa
            StorageMode otherMode = (mode == StorageMode.FILE_CHANNEL) ? StorageMode.MMAP : StorageMode.FILE_CHANNEL;
            try (PageStore cross = PageStore.open(file, otherMode, pageSize)) {
                assertEquals(10, cross.pageCount());
                for (int p = 0; p < 10; p++) {
                    cross.readPage(p, readBuf, 0);
                    assertEquals(p, SlottedPage.getInt(readBuf, 0));
                    assertEquals(~p, SlottedPage.getInt(readBuf, pageSize - 4));
                }
            }
        }
    }

    @Test
    void bufferPoolClockEvictionDirtyWritebackAndPinGuard() {
        InMemoryPageStore store = new InMemoryPageStore(512);
        try (BufferPool pool = new BufferPool(store, 8)) {
            // Allocate 64 pages through an 8-frame pool (forces heavy eviction + dirty writeback)
            for (int i = 0; i < 64; i++) {
                int f = pool.allocateNewPage();
                int pid = pool.pageId(f);
                assertEquals(i, pid);
                SlottedPage.putInt(pool.frameData(f), 0, i * 17 + 3);
                pool.unpinDirty(f);
            }
            assertTrue(pool.evictions() >= 56);
            assertEquals(0, pool.pinnedFrameCount());

            // Random reads and updates across all 64 pages
            Random rng = new Random(12345L);
            int[] expected = new int[64];
            for (int i = 0; i < 64; i++) {
                expected[i] = i * 17 + 3;
            }
            for (int step = 0; step < 500; step++) {
                int pid = rng.nextInt(64);
                int f = pool.pin(pid);
                assertEquals(expected[pid], SlottedPage.getInt(pool.frameData(f), 0));
                if (rng.nextBoolean()) {
                    int nextVal = rng.nextInt();
                    SlottedPage.putInt(pool.frameData(f), 0, nextVal);
                    expected[pid] = nextVal;
                    pool.unpinDirty(f);
                } else {
                    pool.unpin(f);
                }
            }
            assertTrue(pool.hits() > 0);
            assertTrue(pool.misses() > 0);
            pool.flushAll();

            // Verify underlying store matches every single page
            byte[] raw = new byte[512];
            for (int i = 0; i < 64; i++) {
                store.readPage(i, raw, 0);
                assertEquals(expected[i], SlottedPage.getInt(raw, 0));
            }

            // Pin all 8 frames -> 9th distinct page must throw IllegalStateException
            int[] pinned = new int[8];
            for (int i = 0; i < 8; i++) {
                pinned[i] = pool.pin(i);
            }
            assertThrows(IllegalStateException.class, () -> pool.pin(8));
            for (int f : pinned) {
                pool.unpin(f);
            }
            assertEquals(0, pool.pinnedFrameCount());
        }
    }
}
