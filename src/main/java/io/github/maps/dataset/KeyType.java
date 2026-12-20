package io.github.maps.dataset;

import java.util.SplittableRandom;

/**
 * Key distributions for benchmarking and memory analysis.
 */
public enum KeyType {

    /**
     * Boxed {@link Integer} keys with non-contiguous, pseudo-random 32-bit values
     * (avoids {@code IntegerCache} skew and exercises realistic hash distribution).
     */
    INTEGER {
        @Override
        public Object makeKey(int index, boolean present, SplittableRandom rng) {
            // (index << 1) | (present ? 0 : 1) is unique for all 0 <= index < 2^30 and
            // disjoint between present/missing; mix32 is a 32-bit bijection so uniqueness
            // is preserved while spreading keys uniformly across all bit positions.
            int raw = (index << 1) | (present ? 0 : 1);
            return Integer.valueOf(mix32(raw));
        }
    },

    /**
     * Fixed-structure ASCII {@link String} keys (24 chars) whose hash codes are pre-warmed
     * so benchmarks measure lookup rather than first-time hash computation, while still
     * exercising {@code String.equals} and object pointer chasing.
     */
    STRING {
        @Override
        public Object makeKey(int index, boolean present, SplittableRandom rng) {
            long h = mix64(((long) index << 1) | (present ? 0L : 1L));
            String key = (present ? "key-p-" : "key-m-") + String.format("%016x", h);
            // Warm cached String.hash so lookups measure steady-state access cost.
            key.hashCode();
            return key;
        }
    },

    /**
     * 36-char RFC 4122 UUIDv4 strings ({@code xxxxxxxx-xxxx-4xxx-yxxx-xxxxxxxxxxxx}).
     * Zero shared prefix (uniform entropy from byte 0): tests how prefix-compressing tries
     * ({@code HOT}, {@code Wormhole}) compress 36-byte random strings down to ~3-4 byte anchors/masks.
     */
    UUID {
        @Override
        public Object makeKey(int index, boolean present, SplittableRandom rng) {
            long raw = ((long) index << 1) | (present ? 0L : 1L);
            long hi = mix64(raw ^ 0x243F_6A88_85A3_08D3L);
            long lo = mix64(raw ^ 0x1319_8A2E_0370_7344L);
            // Set RFC 4122 version 4 and variant 10xx; embed exact raw in low 48 bits of lo
            // (bijected via mix64(raw) + parity bit) so present & missing are 100% disjoint
            // while sharing identical prefix distribution.
            hi = (hi & 0xFFFF_FFFF_FFFF_0FFFL) | 0x0000_0000_0000_4000L;
            long unique32 = Integer.toUnsignedLong(mix32((index << 1) | (present ? 0 : 1)));
            long unique48 = ((lo & 0xFFFFL) << 32) | unique32;
            lo = (lo & 0x3FFF_0000_0000_0000L) | 0x8000_0000_0000_0000L | unique48;
            String key = formatUuid(hi, lo);
            key.hashCode();
            return key;
        }
    },

    /**
     * Long (~122-128 char) hierarchical REST URLs with ~105 bytes of shared prefix across
     * origins, tenants, and workspace paths. Present and missing keys share identical prefixes
     * and diverge only in the trailing resource/revision segment, directly stressing deep
     * prefix compression (&gt; 16 bytes) and {@code String.compareTo}/{@code equals} scans.
     */
    URL {
        private static final String[] ORIGINS = {
                "https://api.cloud-platform.example.com",
                "https://cdn.cloud-platform.example.com",
                "https://app.cloud-platform.example.com",
                "https://auth.cloud-platform.example.com"
        };
        private static final String[] TENANTS = {
                "/v2/organizations/enterprise-acme",
                "/v2/organizations/enterprise-globex",
                "/v2/organizations/enterprise-initech",
                "/v2/organizations/enterprise-umbrella"
        };
        private static final String[] PATHS = {
                "/workspaces/prod-us-east/documents/",
                "/workspaces/prod-eu-west/documents/",
                "/workspaces/staging-us/artifacts/",
                "/workspaces/prod-ap-ne/snapshots/"
        };

        @Override
        public Object makeKey(int index, boolean present, SplittableRandom rng) {
            long h = mix64(index * 0x9E3779B97F4A7C15L);
            String origin = ORIGINS[(int) (h & 3L)];
            String tenant = TENANTS[(int) ((h >>> 2) & 3L)];
            String path = PATHS[(int) ((h >>> 4) & 3L)];
            long tail = mix64(((long) index << 1) | (present ? 0L : 1L));
            int rev = (int) ((tail >>> 56) & 0x3FL);
            // Encode exact 32-bit bijected index in seg1 + present parity in seg2 so present/missing
            // are 100% disjoint while sharing the exact same ~105-char hierarchical prefix.
            long seg1 = Integer.toUnsignedLong(mix32((index << 1) | (present ? 0 : 1)));
            long seg2 = (tail & 0xFFFEL) | (present ? 0L : 1L);
            StringBuilder sb = new StringBuilder(132);
            sb.append(origin).append(tenant).append(path);
            appendHex(sb, seg1, 8);
            sb.append('-');
            appendHex(sb, seg2, 4);
            sb.append("/rev-");
            sb.append((char) ('0' + (rev / 10)));
            sb.append((char) ('0' + (rev % 10)));
            String key = sb.toString();
            key.hashCode();
            return key;
        }
    },

    /**
     * Salesforce-like 18-char case-safe IDs ({@code PPPII000RRRRRRRCCC}):
     * 3-char SObject prefix + 2-char pod/instance + {@code "000"} (8-byte shared prefix),
     * 7-char base-62 record identifier, and authentic 3-char 5-bit uppercase checksum suffix.
     * Present and missing IDs share identical 8-byte prefixes.
     */
    SFDC_ID18 {
        private static final String[] OBJ_PREFIXES = {
                "001", "003", "005", "006", "00Q", "500", "a0B", "a0C"
        };
        private static final String[] PODS = {"5g", "5h", "8c", "Dn"};
        private static final char[] BASE62 =
                "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz".toCharArray();
        private static final char[] CHECKSUM_TABLE = "ABCDEFGHIJKLMNOPQRSTUVWXYZ012345".toCharArray();

        @Override
        public Object makeKey(int index, boolean present, SplittableRandom rng) {
            long h = mix64(index * 0xBF58476D1CE4E5B9L);
            String prefix = OBJ_PREFIXES[(int) (h & 7L)];
            String pod = PODS[(int) ((h >>> 3) & 3L)];
            // 7-char base-62 space is 62^7 = 3.52e12; (2^19 - 1) * 4_000_000 + 2_000_000 = 2.10e12 < 62^7,
            // guaranteeing strict uniqueness & present/missing disjointness for all index < 1_000_000.
            long payload = ((h >>> 6) & 0x0000_0000_0007_FFFFL) * 4_000_000L
                    + (((long) index << 1) | (present ? 0L : 1L));
            char[] buf = new char[18];
            buf[0] = prefix.charAt(0);
            buf[1] = prefix.charAt(1);
            buf[2] = prefix.charAt(2);
            buf[3] = pod.charAt(0);
            buf[4] = pod.charAt(1);
            buf[5] = '0';
            buf[6] = '0';
            buf[7] = '0';
            long rem = payload;
            for (int pos = 14; pos >= 8; pos--) {
                int digit = (int) Long.remainderUnsigned(rem, 62L);
                buf[pos] = BASE62[digit];
                rem = Long.divideUnsigned(rem, 62L);
            }
            // Authentic SFDC 18-char checksum: 3 chunks of 5 chars, bit j set iff buf[chunk*5+j] is 'A'..'Z'
            for (int chunk = 0; chunk < 3; chunk++) {
                int mask = 0;
                int base = chunk * 5;
                for (int j = 0; j < 5; j++) {
                    char c = buf[base + j];
                    if (c >= 'A' && c <= 'Z') {
                        mask |= (1 << j);
                    }
                }
                buf[15 + chunk] = CHECKSUM_TABLE[mask];
            }
            String key = new String(buf);
            key.hashCode();
            return key;
        }
    };

    public abstract Object makeKey(int index, boolean present, SplittableRandom rng);

    private static String formatUuid(long hi, long lo) {
        char[] c = new char[36];
        putHex(c, 0, hi >>> 32, 8);
        c[8] = '-';
        putHex(c, 9, hi >>> 16, 4);
        c[13] = '-';
        putHex(c, 14, hi, 4);
        c[18] = '-';
        putHex(c, 19, lo >>> 48, 4);
        c[23] = '-';
        putHex(c, 24, lo, 12);
        return new String(c);
    }

    private static final char[] HEX = "0123456789abcdef".toCharArray();

    private static void putHex(char[] dst, int offset, long val, int digits) {
        for (int i = digits - 1; i >= 0; i--) {
            dst[offset + i] = HEX[(int) (val & 0xFL)];
            val >>>= 4;
        }
    }

    private static void appendHex(StringBuilder sb, long val, int digits) {
        for (int i = (digits - 1) * 4; i >= 0; i -= 4) {
            sb.append(HEX[(int) ((val >>> i) & 0xFL)]);
        }
    }

    private static int mix32(int z) {
        z = (z ^ (z >>> 16)) * 0x85EBCA6B;
        z = (z ^ (z >>> 13)) * 0xC2B2AE35;
        return z ^ (z >>> 16);
    }

    private static long mix64(long z) {
        z = (z ^ (z >>> 30)) * 0xBF58476D1CE4E5B9L;
        z = (z ^ (z >>> 27)) * 0x94D049BB133111EBL;
        return z ^ (z >>> 31);
    }
}
