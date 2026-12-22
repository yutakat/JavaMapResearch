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
    },

    /**
     * Variable-length (~22-85 char) natural-language / technical phrase keys whose words are
     * sampled from a 2,048-word vocabulary under a Zipf(&alpha; = 1.0) power-law distribution
     * (heavy head + long tail). Present and missing keys share the exact same Zipfian word
     * prefix distribution and diverge only in the trailing disambiguator.
     */
    ZIPF_TEXT {
        @Override
        public Object makeKey(int index, boolean present, SplittableRandom rng) {
            long h = mix64(index * 0x9E37_79B9_7F4A_7C15L ^ 0x517C_C1B7_2722_0A95L);
            int wordCount = 3 + (int) (h & 3L); // 3..6 Zipfian words
            StringBuilder sb = new StringBuilder(64);
            long st = h;
            for (int w = 0; w < wordCount; w++) {
                if (w > 0) sb.append(' ');
                st = mix64(st + 0x9E37_79B9_7F4A_7C15L);
                double u = ((st >>> 11) * 0x1.0p-53);
                sb.append(ZIPF_WORDS[sampleZipf(ZIPF_WORDS_CDF, u)]);
            }
            sb.append('-');
            long uniq = Integer.toUnsignedLong(mix32((index << 1) | (present ? 0 : 1)));
            appendHex(sb, uniq, 8);
            String key = sb.toString();
            key.hashCode();
            return key;
        }
    },

    /**
     * Variable-length (~40-155 char) realistic web/API URLs whose hosts (256 ranks), path
     * segments (1,024 ranks, 2..5 segments), and optional query parameters follow a Zipf(&alpha; = 1.0)
     * power-law distribution — unlike the uniform 64-template {@link #URL}, this creates a genuine
     * heavy tail of domains, directories, and variable key lengths.
     */
    ZIPF_URL {
        @Override
        public Object makeKey(int index, boolean present, SplittableRandom rng) {
            long h = mix64(index * 0xBF58_476D_1CE4_E5B9L ^ 0x94D0_49BB_1331_11EBL);
            long st = h;
            StringBuilder sb = new StringBuilder(128);
            sb.append((h & 7L) == 0L ? "http://" : "https://");

            st = mix64(st + 0x9E37_79B9_7F4A_7C15L);
            sb.append(ZIPF_HOSTS[sampleZipf(ZIPF_HOSTS_CDF, (st >>> 11) * 0x1.0p-53)]);

            int depth = 2 + (int) ((h >>> 3) & 3L); // 2..5 path segments
            for (int d = 0; d < depth; d++) {
                sb.append('/');
                st = mix64(st + 0x9E37_79B9_7F4A_7C15L);
                sb.append(ZIPF_SEGMENTS[sampleZipf(ZIPF_SEGMENTS_CDF, (st >>> 11) * 0x1.0p-53)]);
            }
            sb.append('/');
            long uniq = Integer.toUnsignedLong(mix32((index << 1) | (present ? 0 : 1)));
            appendHex(sb, uniq, 8);

            // ~50% include Zipfian query parameters
            if ((h & 0x20L) != 0L) {
                st = mix64(st + 0x9E37_79B9_7F4A_7C15L);
                sb.append('?').append(ZIPF_QUERIES[sampleZipf(ZIPF_QUERIES_CDF, (st >>> 11) * 0x1.0p-53)]);
            }
            String key = sb.toString();
            key.hashCode();
            return key;
        }
    };

    public abstract Object makeKey(int index, boolean present, SplittableRandom rng);

    /* ===================== Deterministic Zipf(alpha = 1.0) Text Vocabularies ===================== */

    private static final String[] BASE_WORDS = {
            "the", "of", "and", "to", "in", "for", "data", "service", "index", "cache",
            "user", "request", "query", "node", "key", "value", "table", "page", "block", "stream",
            "search", "prefix", "tree", "hash", "map", "store", "memory", "disk", "read", "write",
            "event", "metric", "order", "item", "record", "field", "column", "row", "group", "shard",
            "cluster", "region", "tenant", "account", "session", "token", "auth", "policy", "config", "state",
            "status", "error", "retry", "timeout", "latency", "batch", "queue", "worker", "thread", "lock",
            "version", "epoch", "snapshot", "delta", "merge", "split", "compact", "encode", "decode", "symbol",
            "alpha", "beta", "gamma", "prod", "stage", "dev", "west", "east", "north", "south",
            "cloud", "edge", "core", "api", "app", "web", "cdn", "gateway", "proxy", "router",
            "client", "server", "broker", "leader", "replica", "primary", "backup", "archive", "log", "trace",
            "span", "profile", "report", "summary", "detail", "list", "view", "filter", "sort", "limit",
            "offset", "cursor", "range", "scan", "lookup", "probe", "bucket", "slot", "entry", "leaf",
            "branch", "root", "path", "segment", "chunk", "slab", "arena", "pool", "buffer", "frame",
            "header", "footer", "payload", "body", "meta", "tag", "label", "name", "type", "kind",
            "code", "mode", "flag", "mask", "bit", "byte", "word", "string", "text", "json",
            "document", "article", "message", "comment", "review", "rating", "score", "rank", "weight", "count",
            "total", "average", "median", "min", "max", "sum", "rate", "ratio", "size", "length",
            "width", "depth", "height", "level", "tier", "layer", "zone", "domain", "host", "port",
            "endpoint", "route", "handler", "action", "method", "result", "output", "input", "source", "target",
            "create", "update", "delete", "insert", "remove", "fetch", "load", "save", "sync", "flush"
    };

    private static final String[] WORD_SUFFIXES = {
            "", "s", "ed", "ing", "er", "ion", "ly", "able", "set", "map", "id", "v2"
    };

    private static final String[] TLDS = {"com", "io", "net", "org", "dev", "cloud", "ai", "co"};
    private static final String[] SUBDOMAINS = {"api", "www", "cdn", "app", "docs", "auth", "data", "edge"};

    private static final String[] ZIPF_WORDS = buildZipfWords(2048);
    private static final double[] ZIPF_WORDS_CDF = buildZipfCdf(ZIPF_WORDS.length, 1.0);

    private static final String[] ZIPF_HOSTS = buildZipfHosts(256);
    private static final double[] ZIPF_HOSTS_CDF = buildZipfCdf(ZIPF_HOSTS.length, 1.0);

    private static final String[] ZIPF_SEGMENTS = buildZipfSegments(1024);
    private static final double[] ZIPF_SEGMENTS_CDF = buildZipfCdf(ZIPF_SEGMENTS.length, 1.0);

    private static final String[] ZIPF_QUERIES = buildZipfQueries(128);
    private static final double[] ZIPF_QUERIES_CDF = buildZipfCdf(ZIPF_QUERIES.length, 1.0);

    private static String[] buildZipfWords(int n) {
        String[] out = new String[n];
        for (int i = 0; i < n; i++) {
            if (i < BASE_WORDS.length) {
                out[i] = BASE_WORDS[i];
            } else {
                int w1 = i % BASE_WORDS.length;
                int suf = (i / BASE_WORDS.length) % WORD_SUFFIXES.length;
                int w2 = (i * 31 + 7) % BASE_WORDS.length;
                if (suf > 0 && i < BASE_WORDS.length * 4) {
                    out[i] = BASE_WORDS[w1] + WORD_SUFFIXES[suf];
                } else {
                    out[i] = BASE_WORDS[w1] + "_" + BASE_WORDS[w2];
                }
            }
        }
        return out;
    }

    private static String[] buildZipfHosts(int n) {
        String[] out = new String[n];
        for (int i = 0; i < n; i++) {
            String sub = SUBDOMAINS[i % SUBDOMAINS.length];
            String w = BASE_WORDS[(i * 7 + 3) % BASE_WORDS.length];
            String tld = TLDS[(i / SUBDOMAINS.length) % TLDS.length];
            out[i] = (i < 16)
                    ? (sub + "." + w + "-platform." + tld)
                    : (sub + "." + w + "-" + (i / 8) + "." + tld);
        }
        return out;
    }

    private static String[] buildZipfSegments(int n) {
        String[] out = new String[n];
        String[] prefixes = {"v1", "v2", "v3", "api", "internal", "public", "org", "team", "proj", "env"};
        for (int i = 0; i < n; i++) {
            if (i < prefixes.length) {
                out[i] = prefixes[i];
            } else if (i < prefixes.length + BASE_WORDS.length) {
                out[i] = BASE_WORDS[i - prefixes.length];
            } else {
                int a = (i * 13 + 5) % BASE_WORDS.length;
                int b = (i * 29 + 11) % BASE_WORDS.length;
                out[i] = BASE_WORDS[a] + "-" + BASE_WORDS[b];
            }
        }
        return out;
    }

    private static String[] buildZipfQueries(int n) {
        String[] keys = {"region", "format", "sort", "limit", "lang", "env", "version", "view"};
        String[] vals = {"us-east", "eu-west", "ap-ne", "json", "desc", "asc", "en", "ja", "prod", "v2", "compact", "full"};
        String[] out = new String[n];
        for (int i = 0; i < n; i++) {
            String k1 = keys[i % keys.length];
            String v1 = vals[(i * 5 + 1) % vals.length];
            if (i < 32) {
                out[i] = k1 + "=" + v1;
            } else {
                String k2 = keys[(i + 3) % keys.length];
                String v2 = vals[(i * 7 + 2) % vals.length];
                out[i] = k1 + "=" + v1 + "&" + k2 + "=" + v2;
            }
        }
        return out;
    }

    private static double[] buildZipfCdf(int n, double alpha) {
        double[] cdf = new double[n];
        double sum = 0.0;
        for (int i = 0; i < n; i++) {
            sum += 1.0 / Math.pow(i + 1.0, alpha);
            cdf[i] = sum;
        }
        for (int i = 0; i < n; i++) {
            cdf[i] /= sum;
        }
        cdf[n - 1] = 1.0;
        return cdf;
    }

    private static int sampleZipf(double[] cdf, double u) {
        int lo = 0;
        int hi = cdf.length - 1;
        while (lo < hi) {
            int mid = (lo + hi) >>> 1;
            if (cdf[mid] < u) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        return lo;
    }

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
