// search.cpp: independent positive-prefix ("live") search for the passage lemma (program B).
// Written from the definitions in NOTE.md, independently of passage.cpp.
//
// Model: levels 1..d, level d is fed by the top input, level 1 emits the bottom row.
// Each level holds the next letter it will emit; an incoming letter l makes it emit
// its letter l times, then flip. Rows (levels) 1..r are counted: L += #letters,
// D += #2 - #1.  Edge cost = 10^6*sigma*D - ppm*L.
//
// Encoding (deliberately unlike passage.cpp): bit i of the state is level d-i (top
// level in bit 0), and a SET bit means the next letter is 1.
// Table construction (deliberately unlike passage.cpp's bottom-up doubling): bottom
// block = levels 1..B by literal expansion; top block = levels B+1..d by literal
// expansion, recording the level-(B+1) output word; a full edge walks that word
// through the bottom table.  Packing: D bits 0..13 (two's complement), L bits 14..35,
// dest bits 36..63.
//
// Usage:
//   search selftest            composed table == one-shot literal expansion, small d (all edges)
//   search run d r ppm cap logroots sign [B] [samples] [kcheckmax]
#include "smooth.h"
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <random>
#include <algorithm>
#include <array>
#include <omp.h>
#include <sys/resource.h>
using namespace std;
typedef uint64_t E;

static inline E pk(uint32_t dest, int64_t L, int64_t D) {
  if (dest >= (1u << 28) || L < 0 || L >= (1 << 22) || D < -8192 || D >= 8192) { fprintf(stderr, "pack range %u %lld %lld\n", dest, (long long)L, (long long)D); abort(); }
  return (uint64_t(dest) << 36) | (uint64_t(L) << 14) | (uint64_t(D) & 0x3fff);
}
static inline uint32_t gdest(E e) { return uint32_t(e >> 36); }
static inline int64_t gL(E e) { return int64_t((e >> 14) & 0x3fffff); }
static inline int64_t gD(E e) { return (int64_t(e << 50)) >> 50; }

// ---- literal expansion on letter arrays ---------------------------------------------
// ph[level] in {1,2} for level 1..d. Feeds word `in` into level `hi`, expands down to
// level `lo`; returns the output of level lo; accumulates counted rows (level <= r).
static vector<uint8_t> expand(vector<uint8_t>& ph, int hi, int lo, int r, vector<uint8_t> w, int64_t& L, int64_t& D) {
  for (int lev = hi; lev >= lo; lev--) {
    vector<uint8_t> out; out.reserve(w.size() * 2);
    uint8_t c = ph[lev];
    for (uint8_t l : w) { for (int t = 0; t < l; t++) out.push_back(c); c = 3 - c; }
    ph[lev] = c;
    if (lev <= r) { L += out.size(); for (uint8_t x : out) D += (x == 2) ? 1 : -1; }
    w.swap(out);
  }
  return w;
}
// state <-> letters. bit i <-> level d-i ; set bit = letter 1.
static void st2ph(int d, uint32_t s, vector<uint8_t>& ph) { ph.assign(d + 1, 0); for (int i = 0; i < d; i++) ph[d - i] = ((s >> i) & 1) ? 1 : 2; }
static uint32_t ph2st(int d, const vector<uint8_t>& ph) { uint32_t s = 0; for (int i = 0; i < d; i++) if (ph[d - i] == 1) s |= 1u << i; return s; }

// one-shot literal edge
static E literal_edge(int d, int r, uint32_t s, int a) {
  vector<uint8_t> ph; st2ph(d, s, ph); int64_t L = 0, D = 0;
  expand(ph, d, 1, r, vector<uint8_t>{uint8_t(a)}, L, D);
  return pk(ph2st(d, ph), L, D);
}

// ---- composed table -----------------------------------------------------------------
struct Table {
  int d, r, B; vector<E> bot; // bottom block: index (sb<<1)|(a-1), local sb bit k <-> level B-k
  E* full = nullptr;          // index (s<<1)|(a-1)
  size_t bytes() const { return (size_t(1) << d) * 2 * sizeof(E); }
  void build(int d_, int r_, int B_) {
    d = d_; r = r_; B = B_; int T = d - B;
    // bottom block by literal expansion over levels B..1 (local d = B)
    bot.assign(size_t(2) << B, 0);
    for (uint32_t sb = 0; sb < (1u << B); sb++) for (int a = 1; a <= 2; a++) bot[(sb << 1) | (a - 1)] = literal_edge(B, r, sb, a);
    // top block: local state st (bit i <-> level d-i, i<T); output word at level B+1
    vector<vector<uint8_t>> word(size_t(2) << T); vector<uint32_t> tdest(size_t(2) << T); vector<int64_t> tL(size_t(2) << T), tD(size_t(2) << T);
    for (uint32_t st = 0; st < (1u << T); st++) for (int a = 1; a <= 2; a++) {
      vector<uint8_t> ph(d + 1, 0); for (int i = 0; i < T; i++) ph[d - i] = ((st >> i) & 1) ? 1 : 2;
      int64_t L = 0, D = 0; size_t k = (st << 1) | (a - 1);
      word[k] = expand(ph, d, B + 1, r, vector<uint8_t>{uint8_t(a)}, L, D);
      uint32_t ns = 0; for (int i = 0; i < T; i++) if (ph[d - i] == 1) ns |= 1u << i;
      tdest[k] = ns; tL[k] = L; tD[k] = D;
    }
    full = (E*)malloc(bytes()); if (!full) abort();
    const E* bt = bot.data();
    #pragma omp parallel for schedule(dynamic, 1)
    for (int64_t k = 0; k < (int64_t(2) << T); k++) {
      const vector<uint8_t>& w = word[k]; uint32_t st = uint32_t(k >> 1); int a = int(k & 1) + 1;
      for (uint32_t sb = 0; sb < (1u << B); sb += 4) {
        uint32_t s0 = sb, s1 = sb + 1, s2 = sb + 2, s3 = sb + 3; int64_t L0 = 0, L1 = 0, L2 = 0, L3 = 0, D0 = 0, D1 = 0, D2 = 0, D3 = 0;
        for (uint8_t x : w) {
          E e0 = bt[(s0 << 1) | (x - 1)], e1 = bt[(s1 << 1) | (x - 1)], e2 = bt[(s2 << 1) | (x - 1)], e3 = bt[(s3 << 1) | (x - 1)];
          s0 = gdest(e0); s1 = gdest(e1); s2 = gdest(e2); s3 = gdest(e3);
          L0 += gL(e0); L1 += gL(e1); L2 += gL(e2); L3 += gL(e3); D0 += gD(e0); D1 += gD(e1); D2 += gD(e2); D3 += gD(e3);
        }
        uint32_t sbs[4] = {s0, s1, s2, s3}; int64_t Ls[4] = {L0, L1, L2, L3}, Ds[4] = {D0, D1, D2, D3};
        for (int j = 0; j < 4; j++) {
          uint32_t from = st | ((sb + j) << T), to = tdest[k] | (sbs[j] << T);
          full[(size_t(from) << 1) | (a - 1)] = pk(to, tL[k] + Ls[j], tD[k] + Ds[j]);
        }
      }
    }
  }
  inline E edge(uint32_t s, int a) const { return full[(size_t(s) << 1) | (a - 1)]; }
};

static long peak_mb() { struct rusage u; getrusage(RUSAGE_SELF, &u); return u.ru_maxrss / 1024; }

// ---- search -------------------------------------------------------------------------
struct Node { int64_t v; uint32_t s; uint32_t pad; Smooth sm; };
struct Res { uint64_t live = 0, unresolved = 0, depthsum = 0; int64_t mx = 0; int longest = 0; uint32_t argroot = 0; int argdepth = 0; };

static Res search(const Table& T, int64_t ppm, int sign, int cap, int logroots, vector<uint64_t>& hist) {
  const uint32_t nroots = 1u << logroots, batch = 1u << min(12, logroots), nb = nroots / batch;
  Res R; hist.assign(cap + 2, 0);
  const int64_t blo = getenv("BLO") ? atoll(getenv("BLO")) : 0, bhi = getenv("BHI") ? atoll(getenv("BHI")) : (int64_t)nb; // optional batch range (chunked runs)
  if (getenv("BLO") || getenv("BHI")) { printf("batch range [%lld,%lld) of %u\n", (long long)blo, (long long)bhi, nb); fflush(stdout); }
  #pragma omp parallel
  {
    Res r; vector<uint64_t> h(cap + 2, 0); vector<Node> a, b; vector<uint32_t> ra, rb; // ra: root of node, for argmax
    #pragma omp for schedule(dynamic, 1)
    for (int64_t bi = 0; bi < (int64_t)nb; bi++) {
      if (bi < blo || bi >= bhi) continue;
      a.clear(); ra.clear();
      for (uint32_t i = 0; i < batch; i++) {
        uint32_t root = uint32_t(bi) + i * nb;                   // strided batches
        if (logroots < T.d) root = uint32_t((uint64_t(root) * 2654435761u) & ((1u << T.d) - 1)); // samples only
        a.push_back(Node{0, root, 0, Smooth()}); ra.push_back(root);
      }
      for (int depth = 1; !a.empty(); depth++) {
        if (depth > cap) { r.unresolved += a.size(); break; }
        b.clear(); rb.clear();
        for (size_t t = 0; t < a.size(); t++) {
          if (t + 16 < a.size()) __builtin_prefetch(&T.full[size_t(a[t + 16].s) << 1]);
          const Node& q = a[t];
          for (int x = 1; x <= 2; x++) {
            E e = T.edge(q.s, x);
            int64_t v = q.v + 1000000LL * sign * gD(e) - ppm * gL(e);
            if (v <= 0) continue;                                 // live needs strictly positive prefixes
            Node c; c.v = v; c.s = gdest(e); c.pad = 0; c.sm = q.sm;
            if (!c.sm.push(uint32_t(x - 1))) continue;
            if (v > r.mx) { r.mx = v; r.argroot = ra[t]; r.argdepth = depth; }
            b.push_back(c); rb.push_back(ra[t]);
          }
        }
        if (!b.empty()) { r.live += b.size(); r.depthsum += uint64_t(depth) * b.size(); h[depth] += b.size(); r.longest = max(r.longest, depth); }
        if (depth == cap && !b.empty()) { r.unresolved += b.size(); b.clear(); }
        a.swap(b); ra.swap(rb);
      }
    }
    #pragma omp critical
    {
      R.live += r.live; R.unresolved += r.unresolved; R.depthsum += r.depthsum; R.longest = max(R.longest, r.longest);
      if (r.mx > R.mx || (r.mx == R.mx && r.argroot < R.argroot)) { R.mx = r.mx; R.argroot = r.argroot; R.argdepth = r.argdepth; }
      for (int i = 0; i <= cap + 1; i++) hist[i] += h[i];
    }
  }
  return R;
}

// ---- Kolakoski check ----------------------------------------------------------------
static void kcheck(const Table& T, int amax) {
  int d = T.d, r = T.r;
  vector<uint8_t> K = {0, 1, 2, 2};                    // 1-indexed
  vector<int64_t> P;                                   // P[n] = K_1+...+K_n
  // generate enough K: P^{d+1}(amax) ~ amax*1.5^(d+1)
  size_t target = 30000000;
  for (size_t i = 3; K.size() <= target; i++) { uint8_t x = (i % 2) ? 1 : 2; for (int t = 0; t < K[i]; t++) K.push_back(x); }
  P.assign(K.size(), 0); for (size_t n = 1; n < K.size(); n++) P[n] = P[n - 1] + K[n];
  vector<int64_t> Dl(K.size(), 0); for (size_t n = 1; n < K.size(); n++) Dl[n] = Dl[n - 1] + (K[n] == 2 ? 1 : -1);
  auto column = [&](int64_t a) { // phase of level l = K[P^{d+1-l}(a)+1]
    vector<uint8_t> ph(d + 1); int64_t x = a;
    for (int t = 1; t <= d; t++) { x = P[x]; ph[d + 1 - t] = K[x + 1]; }
    return ph2st(d, ph);
  };
  int ok = 0, tot = 0;
  for (int64_t a = 2; a <= amax; a++) {
    int64_t Pa[64]; Pa[0] = a; bool fits = true;
    for (int t = 1; t <= d + 1; t++) { if (Pa[t - 1] + 2 >= (int64_t)P.size()) { fits = false; break; } Pa[t] = P[Pa[t - 1]]; }
    if (!fits || Pa[d + 1] + 2 >= (int64_t)P.size()) break;
    tot++;
    uint32_t s = column(a); int64_t L = 0, D = 0; bool chain = true;
    for (int64_t n = a + 1; n <= Pa[1]; n++) {
      E e = T.edge(s, K[n]); L += gL(e); D += gD(e); s = gdest(e);
      if (s != column(n)) chain = false;
    }
    int64_t Lw = Pa[d + 1] - Pa[d + 1 - r], Dw = Dl[Pa[d + 1]] - Dl[Pa[d + 1 - r]];
    if (chain && L == Lw && D == Dw) ok++;
    else printf("kcheck FAIL a=%lld chain=%d L=%lld/%lld D=%lld/%lld\n", (long long)a, chain, (long long)L, (long long)Lw, (long long)D, (long long)Dw);
  }
  printf("kcheck d=%d r=%d: %d/%d walks from K's column reproduce rows %d..%d (L and D) and every next column\n", d, r, ok, tot, d + 1 - r, d);
  fflush(stdout);
}


// ---- positive control: K's own top walk, maximum segment cost (must be <= B) ----------
static void kwalk(const Table& T, const vector<int64_t>& ppms) {
  int d = T.d;
  vector<uint8_t> K = {0, 1, 2, 2};
  for (size_t i = 3; K.size() <= 30000000; i++) { uint8_t x = (i % 2) ? 1 : 2; for (int t = 0; t < K[i]; t++) K.push_back(x); }
  vector<int64_t> P(K.size(), 0); for (size_t n = 1; n < K.size(); n++) P[n] = P[n - 1] + K[n];
  vector<uint8_t> ph(d + 1); int64_t x = 2;
  for (int t = 1; t <= d; t++) { x = P[x]; ph[d + 1 - t] = K[x + 1]; }
  uint32_t s0 = ph2st(d, ph); size_t nmax = K.size() - 1;
  for (int64_t ppm : ppms) for (int sg : {1, -1}) {
    uint32_t s = s0; int64_t run = 0, best = 0, tot = 0, lo = 0; size_t bend = 0;
    for (size_t n = 3; n <= nmax; n++) {
      E e = T.edge(s, K[n]); s = gdest(e);
      int64_t c = 1000000LL * sg * gD(e) - ppm * gL(e);
      run = max<int64_t>(0, run + c); tot += c; lo = min(lo, tot);
      if (run > best) { best = run; bend = n; }
    }
    printf("kwalk sign=%+d ppm=%lld top letters 3..%zu: max segment cost=%lld (ends at n=%zu), total=%lld, min prefix=%lld\n",
           sg, (long long)ppm, nmax, (long long)best, bend, (long long)tot, (long long)lo);
    fflush(stdout);
  }
}

int main(int argc, char** argv) {
  if (argc < 2) return 1;
  if (!strcmp(argv[1], "selftest")) {
    long long edges = 0, bad = 0;
    for (auto c : vector<array<int, 3>>{{4, 2, 1}, {6, 3, 2}, {8, 4, 4}, {10, 5, 7}, {12, 6, 9}, {14, 7, 7}, {16, 8, 10}, {18, 9, 15}, {20, 10, 15}}) {
      Table T; T.build(c[0], c[2], c[1]);
      for (uint32_t s = 0; s < (1u << c[0]); s++) for (int a = 1; a <= 2; a++) { edges++; if (T.edge(s, a) != literal_edge(c[0], c[2], s, a)) bad++; }
      printf("selftest d=%d B=%d r=%d edges=%u mismatches=%lld\n", c[0], c[1], c[2], 2u << c[0], bad); fflush(stdout);
      free(T.full);
    }
    puts(bad ? "SELFTEST FAIL" : "SELFTEST OK"); return bad ? 1 : 0;
  }
  if (!strcmp(argv[1], "run")) {
    int d = atoi(argv[2]), r = atoi(argv[3]); vector<int64_t> ppms; { char* q = argv[4]; while (*q) { ppms.push_back(strtoll(q, &q, 10)); if (*q == ',') q++; } } int cap = atoi(argv[5]), lr = atoi(argv[6]), sg = atoi(argv[7]);
    int B = argc > 8 ? atoi(argv[8]) : d / 2; int samples = argc > 9 ? atoi(argv[9]) : 0; int kmax = argc > 10 ? atoi(argv[10]) : 0;
    double t0 = omp_get_wtime(); Table T; T.build(d, r, B);
    printf("table d=%d r=%d B=%d bytes=%zu build_s=%.1f peak_MB=%ld\n", d, r, B, T.bytes(), omp_get_wtime() - t0, peak_mb()); fflush(stdout);
    if (samples) {
      mt19937_64 g(20261215); long long bad = 0; int64_t maxL = 0, maxD = 0;
      for (int i = 0; i < samples; i++) { uint32_t s = uint32_t(g() & ((1ull << d) - 1)); int a = 1 + int(g() & 1); E e = T.edge(s, a); if (e != literal_edge(d, r, s, a)) bad++; maxL = max(maxL, gL(e)); }
      for (uint64_t s = 0; s < (uint64_t(1) << d); s++) for (int a = 1; a <= 2; a++) { E e = T.edge(uint32_t(s), a); maxL = max(maxL, gL(e)); maxD = max<int64_t>(maxD, llabs(gD(e))); }
      printf("sample: %d random edges vs one-shot literal expansion, mismatches=%lld; table max L=%lld max|D|=%lld\n", samples, bad, (long long)maxL, (long long)maxD); fflush(stdout);
      if (bad) return 1;
    }
    if (kmax) kcheck(T, kmax);
    if (getenv("KWALK")) { kwalk(T, ppms); return 0; }
    bool ok = (lr == d);
    for (int64_t ppm : ppms) for (int s : {1, -1}) if (sg == 0 || sg == s) {
      double t1 = omp_get_wtime(); vector<uint64_t> h;
      Res R = search(T, ppm, s, cap, lr, h);
      printf("sign=%+d ppm=%lld roots=2^%d live=%llu longest=%d maxB=%lld (root %u depth %d) depthsum=%llu unresolved=%llu seconds=%.1f peak_MB=%ld\n",
             s, (long long)ppm, lr, (unsigned long long)R.live, R.longest, (long long)R.mx, R.argroot, R.argdepth, (unsigned long long)R.depthsum,
             (unsigned long long)R.unresolved, omp_get_wtime() - t1, peak_mb());
      printf("hist sign=%+d:", s); for (int i = 1; i <= R.longest; i += (R.longest > 40 ? 10 : 1)) printf(" %d:%llu", i, (unsigned long long)h[i]); printf("\n");
      fflush(stdout); ok = ok && !R.unresolved;
    }
    puts(lr < d ? "SAMPLE" : ok ? "EXHAUSTED (no live word reaches cap)" : "OPEN");
    free(T.full); return 0;
  }
  return 1;
}
