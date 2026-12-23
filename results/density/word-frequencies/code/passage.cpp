// passage.cpp : exhaustive search for driver words all of whose prefixes have positive cost (NOTE.md, section 6). Exact integers.
//   g++ -std=c++17 -O3 passage.cpp -o passage
//   ./passage search d r ppm sign cap k g[0] ... g[2^(k+1)-1]      all 2^d states
//   ./passage count  d r k g[0] ... g[2^(k+1)-1] state driver      total count and length for one driver word (test mode)
// Levels d (top) .. 1 (bottom); a state has one bit per level, bit j-1 = 1 iff level j writes the letter 2 next.  Level j writes row j.
// A letter x fed to level j+k-1 (1 <= j <= r) while levels j+k-1..j are in phases c_{j+k-1}..c_j counts g[(x-1)*2^k + sum_i 2^i [c_{j+i} = 2]].
// cost of a driver word = 10^6 * sign * (sum of the counts for rows 1..r) - ppm * (letters written in rows 1..r).
// Output: live words (nonempty, over all states), longest live word, largest cost.  CERTIFIED iff the live tree is finite (no cap reached).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std;
using U = uint32_t; using Z = int64_t; using L = uint64_t;

struct Arc {                                  // 28 bits next state, 21 bits length, 15 bits signed count; every field is range-checked
  uint64_t raw = 0;
  Arc() {}
  Arc(U t, Z l, Z g) {
    if (t >= (1u<<28) || l < 0 || l >= (1<<21) || g >= 16384 || g < -16384) { puts("RANGE"); exit(3); }
    raw = t | (L(l)<<28) | (L(g)<<49);
  }
  U to() const { return raw & ((1u<<28)-1); }
  Z len() const { return (raw>>28) & ((1u<<21)-1); }
  Z cnt() const { return Z(raw)>>49; }
};
struct Pair { Arc a[2]; };
vector<Pair> tab;

struct Stack {                                // online test for finite smooth words, one half-byte per derivative (as in density-bound)
  unsigned char s[16] = {};                   // 8 = in use, 4 = not the first run, 2 = run of length 2, 1 = the letter is 2
  bool push(int x) {
    for (int i = 0; i < 32; i++) {
      int p = 4*(i&1); auto &b = s[i/2]; int a = (b>>p)&15;
      if (!a) { b |= (8+x)<<p; return true; }
      if ((a&1) == x) { if (a&2) return false; b |= 2<<p; x = 1; }                  // run of length 2: pass on the letter 2
      else { b = (b & ~(15<<p)) | ((12+x)<<p); if ((a&2) || !(a&4)) return true; x = 0; }   // an inner run of length 1 closes
    }
    puts("STACK"); exit(4);
  }
};
struct Task { Z v; U s; Stack st; };

void build(int d, int r, int k, const vector<Z> &g) {
  tab.assign(1, Pair());
  for (int h = 1; h <= d; h++) {              // add level h on top of the table for levels h-1..1
    U m = 1u<<(h-1); vector<Pair> b(2*(size_t)m); Z own = h <= r; int j = h-k+1;
    for (U t = 0; t < 2*m; t++) {
      U s = t & (m-1); int c = t>>(h-1);
      Arc u = tab[s].a[c], w = tab[u.to()].a[c]; U flip = (1-c)*m;
      for (int x = 0; x < 2; x++) {
        Z G = (j >= 1 && j <= r) ? g[((size_t)x<<k) + ((t>>(j-1)) & ((1u<<k)-1))] : 0;
        b[t].a[x] = x ? Arc(w.to()+flip, u.len()+w.len()+2*own, u.cnt()+w.cnt()+G) : Arc(u.to()+flip, u.len()+own, u.cnt()+G);
      }
    }
    tab.swap(b);
  }
}
vector<Z> read_g(char **v, int k) { vector<Z> g; for (int i = 0; i < (2<<k); i++) g.push_back(atoll(v[i])); return g; }

int main(int c, char **v) {
  if (c > 5 && !strcmp(v[1], "count")) {
    int d = atoi(v[2]), r = atoi(v[3]), k = atoi(v[4]);
    if (c != 7+(2<<k) || d > 28 || r+k-1 > d) { puts("args"); return 1; }
    build(d, r, k, read_g(v+5, k)); U s = strtoul(v[5+(2<<k)], 0, 10); Z G = 0, N = 0;
    for (char *q = v[6+(2<<k)]; *q; q++) { Arc e = tab[s].a[*q-'1']; G += e.cnt(); N += e.len(); s = e.to(); }
    printf("%lld %lld\n", (long long)G, (long long)N); return 0;
  }
  if (c < 8 || strcmp(v[1], "search")) { puts("args"); return 1; }
  int d = atoi(v[2]), r = atoi(v[3]); Z ppm = atoll(v[4]), sign = atoll(v[5]); int cap = atoi(v[6]), k = atoi(v[7]);
  if (c != 8+(2<<k) || d > 28 || d < 13 || r+k-1 > d || ppm <= 0 || llabs(sign) != 1) { puts("args"); return 1; }
  build(d, r, k, read_g(v+8, k));
  const U step = 1u<<13, roots = 1u<<d; L live = 0; Z mx = 0; int longest = 0; vector<Task> a, b;
  for (U st = 0; st < roots; st += step) {
    a.clear(); for (U s = st; s < st+step; s++) a.push_back({0, s, {}});
    for (int dep = 1; !a.empty(); dep++) {
      if (dep > cap || a.size() > 20000000) { printf("OPEN (length %d reached in block %u)\n", dep-1, st); return 2; }
      b.clear();
      for (size_t t = 0; t < a.size(); t++) {
        if (t+24 < a.size()) __builtin_prefetch(&tab[a[t+24].s], 0, 1);
        const Task &q = a[t]; Pair e = tab[q.s];
        for (int x = 0; x < 2; x++) {
          Z val = q.v + 1000000*sign*e.a[x].cnt() - ppm*e.a[x].len(); if (val <= 0) continue;
          Stack z = q.st; if (!z.push(x)) continue;
          mx = max(mx, val); b.push_back({val, e.a[x].to(), z});
        }
      }
      live += b.size(); if (!b.empty()) longest = max(longest, dep); a.swap(b);
    }
  }
  printf("live=%llu longest=%d max=%lld CERTIFIED\n", (unsigned long long)live, longest, (long long)mx);
}
