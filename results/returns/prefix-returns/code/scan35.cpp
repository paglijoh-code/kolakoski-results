// scan35.cpp (first program) -- deep zero-column scan for the Kolakoski sequence K = 1 2 2 1 1 2 ...
//
// For every cut m = 1..X it computes the first D = 35 bits of the column
//     col(m) = (m, P(m), P^2(m), ...) mod 2,     P(m) = K_1 + ... + K_m,
// and logs every cut whose column starts with at least T zeros, together with
// P(m) and the letters K_m..K_{m+4}.  It also keeps the full histogram of
// J(m) = number of leading zeros (capped at D).
//
// Method.  Crossing the letter c from a cut with phase vector (i,t) gives
//     g_c(i,t) = (1-i, g_{1+i}^c t)                      (reference: slow()).
// The flip of level k depends only on the phases 0..k-2, so the action of a word
// on e consecutive levels is a "portrait" of 2^(e-1) bits,
// one bit for each level and each value of the levels that it depends on.
// Here: levels 0..11 by a next-state table (L1 resident), levels 12..17 by
// 32-bit portraits indexed by (letter, levels 0..11), levels 18..24 by 64-bit
// portraits indexed by (letter, levels 0..17), levels 25..34 by 512-bit
// portraits (one cache line) indexed by (letter, levels 0..24).  The address of
// each larger table depends only on the cheaper chains, so the three stages run
// as a pipeline of three threads over batches of 65536 cuts, each stage
// prefetching its own table; no dependency chain runs through main memory.
// K itself is produced by expanding depth-12 tiles of a coarse copy of K
// (Eppstein's bit generator), so no large letter buffer is needed.
//
// Build:  g++ -O3 -march=native -fopenmp -pthread -o scan35 scan35.cpp
// Run:    ./scan35 X [T=24] [selftest=1] [resume.ck]  > scan35.out 2> scan35.err
//         X is rounded down to a multiple of 65536; a checkpoint scan35.ck is written every 2^36 cuts
//         and at the end, and a run can be continued from it (same T) with a larger X.
#include <bits/stdc++.h>
#include <immintrin.h>
#include <omp.h>
#include <sys/mman.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64; typedef unsigned __int128 u128;

static const int D1 = 12, EA = 6, EB = 7, E3 = 10, DMID = D1 + EA, DBIG = D1 + EA + EB, DTOT = DBIG + E3, K0 = 12;

// ---- reference action -----------------------------------------------------
// a = letter-1, x = phase bits (bit 0 = level 0), n = depth
static u64 slow(u32 a, u64 x, int n) {
    if (!n) return 0;
    u32 c = x & 1; u64 t = x >> 1;
    for (u32 j = 0; j <= a; ++j) t = slow(c, t, n - 1);
    return (1 - c) + 2 * t;
}

// ---- portraits ------------------------------------------------------------
// bit 0: flip of level 0; bit 1: flip of level 1;
// bit 2^(k-1) + (x mod 2^(k-1)): flip of level k >= 2 for input x.
static inline u32 gb(const u64 *p, u32 i) { return (p[i >> 6] >> (i & 63)) & 1; }
static inline void sb(u64 *p, u32 i, u32 b) { p[i >> 6] |= (u64)b << (i & 63); }
static inline u32 act(const u64 *p, u32 x, int e) {
    u32 f = gb(p, 0);
    if (e > 1) f |= gb(p, 1) << 1;
    for (int k = 2; k < e; ++k) f |= gb(p, (1u << (k - 1)) + (x & ((1u << (k - 1)) - 1))) << k;
    return x ^ f;
}
// out = portrait of (b after a)
static void compose(u64 *out, const u64 *b, const u64 *a, int e) {
    int W = max(1, (1 << (e - 1)) / 64);
    for (int i = 0; i < W; ++i) out[i] = 0;
    sb(out, 0, gb(a, 0) ^ gb(b, 0));
    if (e > 1) sb(out, 1, gb(a, 1) ^ gb(b, 1));
    if (e <= 2) return;
    // Y[p] = image under a of the prefix p (low bits), built level by level
    static thread_local vector<u32> Y; Y.assign((size_t)1 << (e - 2), 0);
    Y[0] = 0;
    for (int k = 0; k <= e - 3; ++k) {
        for (u32 low = 0; low < (1u << k); ++low) {
            u32 fl = k == 0 ? gb(a, 0) : k == 1 ? gb(a, 1) : gb(a, (1u << (k - 1)) + (low & ((1u << (k - 1)) - 1)));
            u32 yl = Y[low];
            Y[low | (1u << k)] = yl | ((1 ^ fl) << k);
            Y[low] = yl | (fl << k);
        }
    }
    for (int k = 2; k < e; ++k) {
        u32 h = 1u << (k - 1);
        for (u32 p = 0; p < h; ++p) sb(out, h + p, gb(a, h + p) ^ gb(b, h + (Y[p] & (h - 1))));
    }
}

// ---- table by doubling (levels are added at the top) -----------------------
// index = 2*phases + (letter-1); nxt = phases after the crossing;
// port  = portrait of the action on the e levels below depth d.
struct Tab { int d, e, W; vector<u32> nxt; u64 *port; size_t bytes; };
static u64 *big_alloc(size_t bytes) {
    void *p = mmap(0, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap"); exit(1); }
    madvise(p, bytes, MADV_HUGEPAGE);
    return (u64 *)p;
}
static Tab build(int d, int e) {
    int W = max(1, (1 << (e - 1)) / 64);
    vector<u32> nx(2, 0);
    size_t by = (size_t)2 * W * 8;
    u64 *po = big_alloc(by);
    for (u32 a = 0; a < 2; ++a) {
        u32 top = e >= 2 ? (1u << (e - 2)) : 1;
        for (u32 p = 0; p < top; ++p) {
            u64 y = slow(a, p, e), fl = y ^ p;
            if (fl & 1) po[a * W] |= 1;                      // idempotent writes
            if (e > 1 && (fl >> 1 & 1)) po[a * W] |= 2;
            for (int k = 2; k < e; ++k) if (fl >> k & 1) {
                u32 i = (1u << (k - 1)) + (p & ((1u << (k - 1)) - 1));
                po[a * W + (i >> 6)] |= 1ull << (i & 63);
            }
        }
    }
    for (int i = 0; i < d; ++i) {
        size_t n = (size_t)2 << i;                           // current number of entries
        vector<u32> nn(2 * n);
        size_t nby = 2 * n * W * 8;
        u64 *np = big_alloc(nby);
        #pragma omp parallel for schedule(static)
        for (size_t v = 0; v < n; ++v) {
            u32 c = v & 1;
            u32 an = nx[v];
            size_t bi = 2 * (size_t)an + c;
            u32 bn = nx[bi];
            nn[2 * v] = 2 * an + (1 - c);
            nn[2 * v + 1] = 2 * bn + (1 - c);
            memcpy(np + 2 * v * W, po + v * W, W * 8);
            compose(np + (2 * v + 1) * W, po + bi * W, po + v * W, e);
        }
        munmap(po, by); po = np; by = nby; nx.swap(nn);
    }
    Tab t; t.d = d; t.e = e; t.W = W; t.nxt.swap(nx); t.port = po; t.bytes = by; return t;
}

// ---- depth-K0 tiles of single letters (for generating K) -------------------
struct Tile { u64 w[8]; u32 len; u32 nxt; };
static vector<Tile> build_tiles(int d) {
    vector<Tile> t(2);
    for (u32 a = 0; a < 2; ++a) { memset(&t[a], 0, sizeof(Tile)); t[a].w[0] = a; t[a].len = 1; t[a].nxt = 0; }
    for (int i = 0; i < d; ++i) {
        size_t n = (size_t)2 << i;
        vector<Tile> u(2 * n);
        for (size_t v = 0; v < n; ++v) {
            u32 c = v & 1;
            const Tile &A = t[v]; const Tile &B = t[2 * (size_t)A.nxt + c];
            u[2 * v] = A; u[2 * v].nxt = 2 * A.nxt + (1 - c);
            Tile C; memset(&C, 0, sizeof C);
            C.len = A.len + B.len; assert(C.len <= 512);
            for (int j = 0; j < 8; ++j) C.w[j] = A.w[j];
            for (u32 j = 0; j < B.len; ++j) if (gb(B.w, j)) sb(C.w, A.len + j, 1);
            C.nxt = 2 * B.nxt + (1 - c);
            u[2 * v + 1] = C;
        }
        t.swap(u);
    }
    return t;
}

// ---- letter stream ---------------------------------------------------------
struct Stream {
    u128 x = ~(u128)0, y = ~(u128)0;   // Eppstein's generator for the coarse copy of K
    u32 u = 0;                         // depth-K0 phases of the coarse cut
    const vector<Tile> *T;
    unsigned char buf[512]; u32 pos = 0, len = 0;
    u64 coarse = 0;
    inline u32 coarse_next() {         // returns letter-1
        u32 r = (u32)(x & 1) ^ 1;      // output [2,1][x&1]  ->  letter-1 = 1 - (x&1)
        u128 f = y & ~(y + 1);
        x ^= f;
        y = (y + 1) | (f & (x >> 1));
        return r;
    }
    inline void refill() {
        u32 c = coarse_next(); ++coarse;
        const Tile &e = (*T)[2 * (size_t)u + c];
        u = e.nxt; len = e.len; pos = 0;
        for (u32 i = 0; i < len; ++i) buf[i] = (e.w[i >> 6] >> (i & 63)) & 1;
    }
    inline u32 next() { if (pos == len) refill(); return buf[pos++]; }
};

static inline u32 act6(u32 p, u32 x) {
    u32 f = p & 3;
    f |= ((p >> (2 + (x & 1))) & 1) << 2;
    f |= ((p >> (4 + (x & 3))) & 1) << 3;
    f |= ((p >> (8 + (x & 7))) & 1) << 4;
    f |= ((p >> (16 + (x & 15))) & 1) << 5;
    return x ^ f;
}
static inline u32 act7(u64 p, u32 x) {
    u32 f = (u32)(p & 3);
    f |= ((p >> (2 + (x & 1))) & 1) << 2;
    f |= ((p >> (4 + (x & 3))) & 1) << 3;
    f |= ((p >> (8 + (x & 7))) & 1) << 4;
    f |= ((p >> (16 + (x & 15))) & 1) << 5;
    f |= ((p >> (32 + (x & 31))) & 1) << 6;
    return x ^ f;
}
static inline u32 act10(const u64 *p, u32 x) {
    u32 y = act7(p[0], x & 127), f = 0;
    f |= ((p[1] >> (x & 63)) & 1) << 7;
    f |= ((p[2 + ((x & 127) >> 6)] >> (x & 63)) & 1) << 8;
    f |= ((p[4 + ((x & 255) >> 6)] >> (x & 63)) & 1) << 9;
    return (x & ~127u) ^ y ^ f;
}

// ---- pipeline plumbing ------------------------------------------------------
static const int BN = 1 << 16, LOOK = 8;
struct Batch { u64 m0; int n; unsigned char let[BN + LOOK]; u32 idxB[BN + 64]; u32 vA[BN]; u32 idx3[BN + 64]; unsigned char vB[BN]; };
struct Queue {
    mutex mu; condition_variable cv; deque<Batch *> q;
    void push(Batch *b) { { lock_guard<mutex> l(mu); q.push_back(b); } cv.notify_one(); }
    Batch *pop() { unique_lock<mutex> l(mu); cv.wait(l, [&] { return !q.empty(); }); Batch *b = q.front(); q.pop_front(); return b; }
};

struct Snap {                            // state at a batch boundary (before batch b)
    u64 b; u128 gx, gy; u32 gu; unsigned char gbuf[512]; u32 gpos, glen; u64 gcoarse;
    unsigned char carry[LOOK]; u32 v1, va, vb, z; u64 sum; u64 hist[DTOT + 2];
};
static const u64 CK = 1 << 20;           // checkpoint every CK batches = 2^36 cuts

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: scan35 X [T=24] [selftest=1] [resume.ck]\n"); return 1; }
    u64 X = strtoull(argv[1], 0, 10);
    X -= X % BN;                           // whole batches only (checkpoints sit on batch boundaries)
    int T = argc > 2 ? atoi(argv[2]) : 24;
    int selftest = argc > 3 ? atoi(argv[3]) : 1;
    const char *resume = argc > 4 ? argv[4] : 0;
    assert(T >= 1 && T <= DBIG);
    double t0 = omp_get_wtime();
    Tab A = build(D1, EA);                 // nxt: levels 0..11, port: levels 12..17
    Tab M = build(DMID, EB);               // port: levels 18..24
    fprintf(stderr, "small tables ready %.1fs\n", omp_get_wtime() - t0);
    Tab B = build(DBIG, E3);               // port: levels 25..34
    fprintf(stderr, "big table ready %.1fs (%.2f GB)\n", omp_get_wtime() - t0, B.bytes / 1e9);
    vector<Tile> TW = build_tiles(K0);
    u32 maxlen = 0; for (auto &e : TW) maxlen = max(maxlen, e.len);
    fprintf(stderr, "tiles ready, max length %u\n", maxlen);
    assert(A.W == 1 && M.W == 1 && B.W == 8);
    vector<uint16_t> nx16(A.nxt.begin(), A.nxt.end());
    vector<u32> pa32((size_t)2 << D1);
    for (size_t i = 0; i < pa32.size(); ++i) pa32[i] = (u32)A.port[i];
    const uint16_t *nxt1 = nx16.data(); const u32 *PA = pa32.data(); const u64 *PB = M.port; const u64 *BIG = B.port;
    auto step35 = [&](u32 c, u64 x) -> u64 {      // one crossing, all 35 levels, via the tables
        u32 v1 = x & ((1u << D1) - 1), va = (x >> D1) & 63, vb = (x >> DMID) & 127, z = (u32)(x >> DBIG);
        u32 idx1 = 2 * v1 + c; u32 idxB = idx1 | (va << (D1 + 1)); size_t idx3 = idxB | ((size_t)vb << (DMID + 1));
        return (u64)nxt1[idx1] | ((u64)act6(PA[idx1], va) << D1) | ((u64)act7(PB[idxB], vb) << DMID) | ((u64)act10(BIG + 8 * idx3, z) << DBIG);
    };

    if (selftest) {
        // (1) letters against a direct generator
        { size_t n = 3000000; vector<unsigned char> k(n + 8, 0); k[1] = 1; k[2] = 2; k[3] = 2;
          size_t j = 3; for (size_t i = 3; j < n; ++i) { int c = (i & 1) ? 1 : 2; for (int r = 0; r < k[i] && j < n; ++r) k[++j] = c; }
          Stream s; s.T = &TW; for (size_t m = 1; m <= n - 4; ++m) { u32 c = s.next(); if (c + 1 != k[m]) { fprintf(stderr, "letter mismatch at %zu\n", m); return 2; } }
          fprintf(stderr, "selftest letters ok\n"); }
        // (2) tables against slow() at depth 35 on random states
        { mt19937_64 rng(12345); int bad = 0;
          for (int it = 0; it < 300; ++it) {
              u64 x = rng() & ((1ull << DTOT) - 1); u32 c = rng() & 1;
              if (it < 40) x &= (1ull << (it % 36)) - 1;
              if (step35(c, x) != slow(c, x, DTOT)) ++bad;
          }
          if (bad) { fprintf(stderr, "table selftest FAILED (%d)\n", bad); return 2; }
          fprintf(stderr, "selftest tables ok %.1fs\n", omp_get_wtime() - t0); }
    }

    Queue qAB, qBC, qFree;
    const int NB = 8;
    for (int i = 0; i < NB; ++i) qFree.push(new Batch);
    u64 nbatch = X / BN, b0 = 0;
    Snap init; memset(&init, 0, sizeof init);
    bool resumed = false;
    if (resume) {
        FILE *f = fopen(resume, "rb"); if (!f || fread(&init, sizeof init, 1, f) != 1) { fprintf(stderr, "cannot read %s\n", resume); return 1; }
        fclose(f); b0 = init.b; resumed = true;
        fprintf(stderr, "resuming at cut %llu\n", (unsigned long long)(b0 * BN));
    }
    mutex smu; map<u64, Snap> snaps;       // partial snapshots, filled by the three stages in order
    // stage 1: letters and levels 0..17
    thread thA([&] {
        Stream s; s.T = &TW; u32 v1 = 0, va = 0; unsigned char carry[LOOK];
        if (resumed) { s.x = init.gx; s.y = init.gy; s.u = init.gu; memcpy(s.buf, init.gbuf, 512); s.pos = init.gpos; s.len = init.glen; s.coarse = init.gcoarse;
                       memcpy(carry, init.carry, LOOK); v1 = init.v1; va = init.va; }
        else for (int i = 0; i < LOOK; ++i) carry[i] = s.next();
        for (u64 b = b0; b <= nbatch; ++b) {
            if ((b % CK == 0 && b > b0) || b == nbatch) {
                lock_guard<mutex> l(smu); Snap &sn = snaps[b]; sn.b = b; sn.gx = s.x; sn.gy = s.y; sn.gu = s.u; memcpy(sn.gbuf, s.buf, 512);
                sn.gpos = s.pos; sn.glen = s.len; sn.gcoarse = s.coarse; memcpy(sn.carry, carry, LOOK); sn.v1 = v1; sn.va = va;
            }
            if (b == nbatch) break;
            Batch *bt = qFree.pop(); bt->m0 = b * BN + 1; bt->n = BN;
            for (int i = 0; i < LOOK; ++i) bt->let[i] = carry[i];
            for (int i = LOOK; i < BN + LOOK; ++i) bt->let[i] = s.next();
            for (int i = 0; i < LOOK; ++i) carry[i] = bt->let[BN + i];
            for (int i = 0; i < BN; ++i) {
                u32 c = bt->let[i];
                u32 idx1 = 2 * v1 + c; bt->idxB[i] = idx1 | (va << (D1 + 1));
                va = act6(PA[idx1], va); v1 = nxt1[idx1];
                bt->vA[i] = v1 | (va << D1);
            }
            for (int i = BN; i < BN + 64; ++i) bt->idxB[i] = 0;
            qAB.push(bt);
        }
    });
    // stage 2: levels 18..24
    thread thB([&] {
        u32 vb = resumed ? init.vb : 0;
        for (u64 b = b0; b <= nbatch; ++b) {
            if ((b % CK == 0 && b > b0) || b == nbatch) { lock_guard<mutex> l(smu); snaps[b].vb = vb; }
            if (b == nbatch) break;
            Batch *bt = qAB.pop();
            for (int i = 0; i < BN; ++i) {
                _mm_prefetch((const char *)(PB + bt->idxB[i + 24]), _MM_HINT_T0);
                u32 ib = bt->idxB[i];
                bt->idx3[i] = ib | (vb << (DMID + 1));
                vb = act7(PB[ib], vb); bt->vB[i] = (unsigned char)vb;
            }
            for (int i = BN; i < BN + 64; ++i) bt->idx3[i] = 0;
            qBC.push(bt);
        }
    });
    // stage 3 (this thread): levels 25..34, histogram, log
    u32 z = resumed ? init.z : 0;
    u64 hist[DTOT + 2]; memset(hist, 0, sizeof hist);
    u64 sum = resumed ? init.sum : 0;
    if (resumed) memcpy(hist, init.hist, sizeof hist);
    const u32 maskT = (1u << T) - 1;
    double t1 = omp_get_wtime();
    auto checkpoint = [&](u64 b) {
        Snap sn; { lock_guard<mutex> l(smu); sn = snaps[b]; snaps.erase(b); }
        sn.z = z; sn.sum = sum; memcpy(sn.hist, hist, sizeof hist);
        FILE *f = fopen("scan35.ck.tmp", "wb"); fwrite(&sn, sizeof sn, 1, f); fclose(f); rename("scan35.ck.tmp", "scan35.ck");
        fprintf(stderr, "checkpoint at cut %llu  P=%llu\n", (unsigned long long)(b * BN), (unsigned long long)sum);
    };
    if (!resumed) printf("# scan35 X=%llu T=%d depth=%d  columns: m J P(m) K[m..m+4]\n", (unsigned long long)X, T, DTOT);
    else printf("# scan35 resumed at %llu, new X=%llu\n", (unsigned long long)(b0 * BN), (unsigned long long)X);
    for (u64 b = b0; b < nbatch; ++b) {
        if (b % CK == 0 && b > b0) checkpoint(b);
        Batch *bt = qBC.pop();
        int n = bt->n;
        for (int i = 0; i < n; ++i) {
            _mm_prefetch((const char *)(BIG + 8 * (size_t)bt->idx3[i + 32]), _MM_HINT_T0);
            z = act10(BIG + 8 * (size_t)bt->idx3[i], z);
            sum += bt->let[i] + 1;
            u32 v = bt->vA[i] | ((u32)bt->vB[i] << DMID);
            int j = v ? __builtin_ctz(v) : (z ? DBIG + __builtin_ctz(z) : DTOT);
            ++hist[j];
            if ((v & maskT) == 0) {
                u64 m = bt->m0 + i;
                printf("%llu %d %llu %d%d%d%d%d\n", (unsigned long long)m, j, (unsigned long long)sum,
                       bt->let[i] + 1, bt->let[i + 1] + 1, bt->let[i + 2] + 1, bt->let[i + 3] + 1, bt->let[i + 4] + 1);
                if (j >= 30) fflush(stdout);
            }
        }
        u64 mend = bt->m0 + n - 1;
        if ((b & 0xffff) == 0xffff) {
            double el = omp_get_wtime() - t1;
            fprintf(stderr, "through %llu  %.0fs  %.2f ns/step\n", (unsigned long long)mend, el, el / ((b - b0 + 1) * (double)BN) * 1e9);
            fflush(stdout);
        }
        qFree.push(bt);
    }
    thA.join(); thB.join();
    checkpoint(nbatch);
    printf("# done X=%llu P(X)=%llu time %.0fs\n", (unsigned long long)X, (unsigned long long)sum, omp_get_wtime() - t1);
    printf("# histogram J: count   (J = number of leading zeros of col(m), 1 <= m <= X; last line is J >= %d)\n", DTOT);
    for (int j = 0; j <= DTOT; ++j) printf("# H %d %llu\n", j, (unsigned long long)hist[j]);
    return 0;
}
