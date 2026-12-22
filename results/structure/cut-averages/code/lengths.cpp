// Exact lengths for all strings of at most M letters (default 25). Prints, for each m, histograms and exact maxima.
// Array index z = string w of m letters: bit k of z is 0 if letter k+1 is 1, and 1 if it is 2. Complement: 2^m-1-z.
// S[z], L[z] = length after m+1 expansions of a 1 and of a 2 with first letters w (the last first letter is irrelevant).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64; typedef vector<u32> V;
struct Max { u64 a = 0, b = 1; void see(u64 x, u64 y) { if ((unsigned __int128)x*b > (unsigned __int128)a*y) a = x, b = y; } };   // largest x/y, exact
static void hist(const char* name, int m, const vector<u64>& h) {
  printf("%s %d", name, m);
  for (size_t v = 1; v < h.size(); v++) if (h[v]) printf(" %zu:%llu", v, (unsigned long long)h[v]);
  puts("");
}
int main(int argc, char** argv) {
  int M = argc > 1 ? atoi(argv[1]) : 25;
  V g1(1,0), g2(1,0), S(1,1), L(1,2);
  for (int m = 0; m <= M; m++) {
    size_t n = size_t(1) << m;
    if (m) {
      V a(n), b(n), s(n), l(n);
      for (size_t z = 0; z < n; z++) {
        u32 u = z >> 1;
        if (z & 1) { a[z] = g2[u] << 1;       b[z] = g2[g2[u]] << 1;       s[z] = L[u]; l[z] = L[u] + L[g2[u]]; }
        else       { a[z] = g1[u] << 1 | 1;   b[z] = g1[g1[u]] << 1 | 1;   s[z] = S[u]; l[z] = S[u] + S[g1[u]]; }
      }
      Max e; size_t h = n/2;                      // e_(m-1): r(w) = (L(w2)-L(w1))/L(w), summed over w and its complement
      for (size_t w = 0; w < h; w++) {
        size_t c = h-1-w; long long x = (long long)l[w+h]-l[w], y = (long long)l[c+h]-l[c];
        e.see(llabs(x*(long long)L[c] + y*(long long)L[w]), u64(L[w])*L[c]);
      }
      printf("e %d %llu %llu\n", m-1, (unsigned long long)e.a, (unsigned long long)e.b);
      g1.swap(a); g2.swap(b); S.swap(s); L.swap(l);
    }
    u32 top = 0; for (u32 x : L) if (x > top) top = x;
    vector<u64> hS(2*top+1), hL(2*top+1), pS(2*top+1), pL(2*top+1);
    Max u, a, r, r221; u64 sumS = 0, sumL = 0, bad = 0;
    for (size_t z = 0; z < n; z++) {
      size_t c = n-1-z; u64 s = S[z], l = L[z];
      sumS += s; sumL += l; hS[s]++; hL[l]++;
      if (m && z < c) { pS[s + S[c]]++; pL[l + L[c]]++; }
      if (m) { u.see(l, l + L[c]); a.see(s, s + S[c]); }
      u64 block = u64(L[c]) + L[g2[c]];
      r.see(s, block); if (s > block) bad++;
      r221.see(s, block + S[g2[g2[c]]]);
    }
    printf("m %d sumS %llu sumL %llu u %llu %llu a %llu %llu rho %llu %llu rho221 %llu %llu bad %llu\n", m,
      (unsigned long long)sumS, (unsigned long long)sumL, (unsigned long long)u.a, (unsigned long long)u.b,
      (unsigned long long)a.a, (unsigned long long)a.b, (unsigned long long)r.a, (unsigned long long)r.b,
      (unsigned long long)r221.a, (unsigned long long)r221.b, (unsigned long long)bad);
    hist("S", m, hS); hist("L", m, hL); hist("PS", m, pS); hist("PL", m, pL);
  }
}
