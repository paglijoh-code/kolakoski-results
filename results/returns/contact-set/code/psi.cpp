// Lower-bound function psi_w(s,p) <= l(s,v) for every ray v in the cylinder [p], |p| = w (NOTE.md, Section 3).
// Exact integers in units of 2^-28, floor rounding. Every value ever stored is a valid lower bound, so the
// order of updates, warm starts from smaller widths, multithreading and stopping early are all harmless.
// Words: first letter = highest bit, bit 1 = letter 2.  A = psi(1,.), B = psi(2,.).
//
// usage:  psi small W TABLEFILE           iterate width W from scratch to convergence; print statistics; save table
//         psi cert UF45 [MAXSWEEPS]       widths 20 -> 23 -> 25 -> 27; stop once every certificate check passes
//                                          (UF45 = first 45 letters of u_f, from vf_digits.py)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <set>
#include <algorithm>
#include <chrono>
#include <cmath>
using namespace std; using U = uint32_t; using L = uint64_t; using LL = unsigned __int128;
static const L S = 1ull << 28;
static int W; static U N, H; static vector<U> G1, G2, A, B;

static inline U ld(const U* p) { return __atomic_load_n(p, __ATOMIC_RELAXED); }
static inline void st(U* p, U x) { __atomic_store_n(p, x, __ATOMIC_RELAXED); }

static void tables(int w) {  // g_s(i x) = bar(i) g_i^s(x), built by front insertion
  vector<U> g{0}, f{0};
  for (int k = 1; k <= w; k++) {
    U m = 1u << (k - 1); vector<U> a(2 * (size_t)m), b(2 * (size_t)m);
    #pragma omp parallel for
    for (long x = 0; x < (long)m; x++) { a[x] = m + g[x]; a[m + x] = f[x]; b[x] = m + g[g[x]]; b[m + x] = f[f[x]]; }
    g.swap(a); f.swap(b);
  }
  G1.swap(g); G2.swap(f);
}

static L sweep() {  // one in-place pass; returns total increase
  L ch = 0;
  #pragma omp parallel for reduction(+:ch) schedule(static, 1 << 15)
  for (long pp = 0; pp < (long)N; pp++) {
    U p = (U)pp; bool two = p >= H; const U* M = two ? B.data() : A.data(); const U* G = two ? G2.data() : G1.data();
    U x = 2 * (p & (H - 1));                       // p = i q ; x = q1, x+1 = q2
    L m0 = ld(M + x), m1 = ld(M + x + 1);
    L a = 2 * min(m0, m1) / 3;
    L b = 2 * min(m0 + ld(M + G[x]), m1 + ld(M + G[x + 1])) / 3; if (b < S) b = S;
    if (b >> 32) { fprintf(stderr, "overflow\n"); exit(3); }
    U oa = ld(&A[p]), ob = ld(&B[p]);
    if (a > oa) { ch += a - oa; st(&A[p], (U)a); }
    if (b > ob) { ch += b - ob; st(&B[p], (U)b); }
  }
  return ch;
}

static void widen(int w) {  // warm start: psi_w(p) = psi_{w0}(prefix of p) is a valid lower bound
  int w0 = W; W = w; N = 1u << w; H = N >> 1; tables(w);
  vector<U> a(N, 0), b(N, (U)S);
  if (w0) for (U p = 0; p < N; p++) { a[p] = A[p >> (w - w0)]; b[p] = B[p >> (w - w0)]; }
  A.swap(a); B.swap(b);
}

static U enc(const string& s, int from, int len) { U x = 0; for (int i = 0; i < len; i++) x = 2 * x + (s[from + i] == '2'); return x; }
static string dec(U p, int k) { string s; for (int i = k - 1; i >= 0; i--) s += ((p >> i) & 1) ? '2' : '1'; return s; }
static U mn(U p, int k) { U b = ~0u; for (U e = 0; e < (1u << (W - k)); e++) b = min(b, B[(p << (W - k)) | e]); return b; }
static U cross(int s, U x) { return s == 1 ? G1[x] : G2[x]; }

// T^n psi at the type (2,u): a^n * sum over row n of psi(type); rays of consecutive row members differ by crossing
// the previous letter, and the first member has ray sigma^n u. Returns 3^n*S-scaled comparison data.
static bool rowbound(const string& u, int n, long double* val, LL* num, LL* den) {
  vector<unsigned char> row{2}, nxt;
  for (int d = 0; d < n; d++) {
    unsigned char col = u[d] - '0'; nxt.clear();
    for (auto s : row) { nxt.push_back(col); if (s == 2) nxt.push_back(col); col = 3 - col; }
    row.swap(nxt);
  }
  U x = enc(u, n, W); LL sum = 0;
  for (auto s : row) { sum += (s == 2 ? B : A)[x]; x = cross(s, x); }
  LL L3 = S; for (int i = 0; i < n; i++) L3 *= 3;
  *num = sum << n; *den = L3; *val = (long double)sum * powl(2.0L / 3, n) / S;
  return true;
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: psi small W FILE | psi cert UF45 [MAXSWEEPS]\n"); return 1; }
  string mode = argv[1];
  if (mode == "small") {
    widen(atoi(argv[2])); int t = 0; while (sweep()) t++;
    LL sb = 0; L sv = 0; for (U p = 0; p < N; p++) { sb += B[p]; sv += B[p] == S; }
    printf("w=%d converged; survivors (psi(2,p)=1) %llu of 2^%d; mean psi(2,.) = %.5f\n", W, (unsigned long long)sv, W,
           (double)((long double)sb / N / S));
    FILE* f = fopen(argv[3], "wb"); fwrite(A.data(), 4, N, f); fwrite(B.data(), 4, N, f); fclose(f);
    fprintf(stderr, "sweeps %d\n", t); return 0;
  }
  string uf = argv[2]; if (uf.size() < 45) { fprintf(stderr, "need 45 letters of u_f\n"); return 1; }
  long maxs = argc > 3 ? atol(argv[3]) : 6000;
  string vf = "112" + uf;
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  for (auto ws : vector<pair<int, int>>{{20, 1500}, {23, 1500}, {25, 1200}}) {
    widen(ws.first); int t = 0; while (t < ws.second && sweep()) t++;
    fprintf(stderr, "w=%d %d sweeps %.0fs psi(2,u_f)=%.6f\n", W, t, el(), (double)B[enc(uf, 0, W)] / S);
  }
  widen(27);
  const set<string> allowed8 = {"11211111", "11211112", "11212111"};
  for (long t = 1; t <= maxs; t++) {
    L ch = sweep();
    if (t % 25 && ch) continue;
    // (1) v_f: T^n psi(2,u_f) > 15/8 at n = 0, and >= 1.8813 at n = 17
    long double v0, v17; LL a0, d0, a17, d17;
    rowbound(uf, 0, &v0, &a0, &d0); rowbound(uf, 17, &v17, &a17, &d17);
    bool c1 = a0 * 8 > d0 * 15, c1b = a17 * 10000 >= d17 * 18813;
    // survivors
    bool c2 = true, c4 = true, c5 = true; int agree = 0; set<string> pre8; L sv = 0;
    for (U p = 0; p < N; p++) if (B[p] == S) {
      sv++; U top = p >> (W - 4);
      if (top != 0b0010u && top != 0b0100u) { c2 = false; continue; }          // [1121] or [1211]
      if (top != 0b0010u) continue;
      pre8.insert(dec(p >> (W - 8), 8));
      U u = p & ((1u << 24) - 1);                                               // 112u: 24 letters of u
      if ((L)mn(u, 24) * 1000 < 1275 * S) c4 = false;                           // psi(u) >= 1.275
      U gu = G2[u << 3] >> 3;                                                   // g u (24 letters); 1gu = 25 letters
      if (mn(gu, 25) == S && (p >> (W - 9)) != enc("112111122", 0, 9)) c5 = false;
      U d = p ^ enc(vf, 0, W); int a = d ? __builtin_clz(d) - (32 - W) : W; agree = max(agree, a);
    }
    bool c3 = true; for (auto& s : pre8) c3 &= allowed8.count(s) > 0;
    bool c6 = agree <= 14;
    fprintf(stderr, "w=27 sweep %ld %.0fs change %.3e T0psi(u_f)=%.6Lf T17psi(u_f)=%.6Lf surv %llu agree %d [%d%d%d%d%d%d%d]\n",
            t, el(), (double)ch, v0, v17, (unsigned long long)sv, agree, c1, c1b, c2, c3, c4, c5, c6);
    if (c1 && c1b && c2 && c3 && c4 && c5 && c6) {
      printf("width 27, exact integer comparisons, all checks pass:\n");
      printf("  psi(2, first 27 letters of u_f) > 15/8                    : yes\n");
      printf("  a^17 * sum of psi over row 17 of (2,u_f) >= 1.8813         : yes\n");
      printf("  every survivor psi(2,p)=1 lies in [1121] or [1211]          : yes\n");
      printf("  8-letter prefixes of survivors in [1121]                   :");
      for (auto& s : pre8) printf(" %s", s.c_str());
      printf("\n  survivors 112u in [1121]: min psi(u) >= 1.275              : yes\n");
      printf("  survivors 112u with psi(1gu)=1 all start with 112111122    : yes\n");
      printf("  longest agreement of a survivor in [1121] with v_f <= 14   : yes (%d)\n", agree);
      return 0;
    }
    if (!ch) break;
  }
  printf("FAIL: checks did not all pass\n"); return 1;
}
