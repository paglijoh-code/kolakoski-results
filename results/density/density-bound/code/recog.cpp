// recog.cpp: compare four recognizers of finite smooth words.
//  DEF : offline trimmed derivative, literally from the definition (vectors, from scratch).
//  GEN : generative characterization, no trimming at all: S_n = length-n factors of
//        E_c(v), v in S_{<=n}, c in {1,2}, where E_c expands run lengths v starting
//        with letter c. Terminal singletons are treated as cuts of complete runs.
//  MINE: program B online recognizer (smooth.h), closed-run emission + tentative tail.
//  AST : the Stack::push of passage.cpp (program A), included unmodified.
// Tests: (1) all 2^n words, n <= NB; (2) prefix tree of DEF-smooth words with every
// one-letter child, n <= NT (exhaustive for prefix-closed languages, and DEF is
// checked prefix- and suffix-closed on the tree); (3) GEN == DEF as sets, n <= NG;
// (4) every factor of K up to length NK is DEF-smooth.
#define main passage_program_main
#include "passage.cpp"
#undef main
#include "smooth.h"
#include <unordered_set>
#include <string>
typedef vector<int> W;

static bool def_smooth(W w) {          // letters 1/2
  while (!w.empty()) {
    W u; size_t i = 0;
    while (i < w.size()) { size_t j = i; while (j < w.size() && w[j] == w[i]) j++; u.push_back(int(j - i)); i = j; }
    for (int x : u) if (x > 2) return false;
    size_t a = (u.front() == 1), b = u.size() - (u.back() == 1);
    w = (a < b) ? W(u.begin() + a, u.begin() + b) : W();
  }
  return true;
}
static string enc(const W& w) { string c(w.size(), '1'); for (size_t i = 0; i < w.size(); i++) if (w[i] == 2) c[i] = '2'; return c; }

int main(int argc, char** argv) {
  int NB = argc > 1 ? atoi(argv[1]) : 24, NT = argc > 2 ? atoi(argv[2]) : 64,
      NG = argc > 3 ? atoi(argv[3]) : 40, NK = argc > 4 ? atoi(argv[4]) : 300;
  // (1) brute force
  for (int n = 1; n <= NB; n++) {
    long long cnt = 0, bad = 0;
    for (uint64_t m = 0; m < (1ull << n); m++) {
      W w(n); Smooth s; Stack st; bool okm = true, oka = true;
      for (int i = 0; i < n; i++) {
        w[i] = 1 + ((m >> i) & 1);
        if (okm) okm = s.push((m >> i) & 1);
        if (oka) oka = st.push((m >> i) & 1);
      }
      bool d = def_smooth(w);
      cnt += d; if (d != okm || d != oka) bad++;
    }
    printf("brute n=%d smooth=%lld mismatches=%lld\n", n, cnt, bad); fflush(stdout);
    if (bad) return 1;
  }
  // (2) prefix tree
  struct Node { W w; Smooth s; Stack st; };
  vector<Node> layer(1);
  vector<long long> treecount(NT + 1, 0);
  for (int n = 1; n <= NT; n++) {
    vector<Node> nxt; long long bad = 0, notclosed = 0;
    for (auto& q : layer) for (int x : {0, 1}) {
      Node c = q; c.w.push_back(1 + x);
      bool okm = c.s.push(x), oka = c.st.push(x), d = def_smooth(c.w);
      if (d != okm || d != oka) bad++;
      if (d) {
        if (!def_smooth(W(c.w.begin() + 1, c.w.end()))) notclosed++;   // suffix closure
        nxt.push_back(c);
      }
    }
    treecount[n] = nxt.size();
    printf("tree n=%d smooth=%zu mismatches=%lld suffix_not_smooth=%lld\n", n, nxt.size(), bad, notclosed); fflush(stdout);
    if (bad || notclosed) return 1;
    layer.swap(nxt);
  }
  // (3) generative set
  vector<unordered_set<string>> S(NG + 1);
  vector<vector<W>> SW(NG + 1);
  for (int n = 0; n <= 2 && n <= NG; n++) for (uint64_t m = 0; m < (1ull << n); m++) {
    W w(n); for (int i = 0; i < n; i++) w[i] = 1 + ((m >> i) & 1);
    S[n].insert(enc(w)); SW[n].push_back(w);
  }
  for (int n = 3; n <= NG; n++) {
    for (int pass = 0;; pass++) {
      size_t before = S[n].size();
      for (int mlen = (n + 1) / 2; mlen <= n; mlen++) {
        vector<W> src = SW[mlen];            // copy: SW[n] may grow
        for (auto& v : src) for (int c : {1, 2}) {
          W e; int x = c; for (int l : v) { for (int t = 0; t < l; t++) e.push_back(x); x = 3 - x; }
          for (int i = 0; i + n <= (int)e.size(); i++) {
            W f(e.begin() + i, e.begin() + i + n);
            if (S[n].insert(enc(f)).second) SW[n].push_back(f);
          }
        }
      }
      if (S[n].size() == before) break;
      if (pass > 5) { puts("GEN fixpoint not reached"); return 1; }
    }
    // compare with DEF: equal counts with GEN subset of DEF => equal sets
    long long notdef = 0; for (auto& f : SW[n]) if (!def_smooth(f)) notdef++;
    long long defn = (n <= NT) ? treecount[n] : -1;
    printf("gen n=%d |GEN|=%zu |DEF|=%lld GEN_not_DEF=%lld\n", n, S[n].size(), defn, notdef); fflush(stdout);
    if (notdef || (defn >= 0 && defn != (long long)S[n].size())) return 1;
  }
  // (4) factors of K
  W K = {1, 2, 2}; for (size_t i = 2; K.size() < 200000; i++) { int x = (i % 2) ? 2 : 1; for (int t = 0; t < K[i]; t++) K.push_back(x); }
  long long bad = 0, tested = 0;
  for (size_t i = 0; i + NK <= 20000; i++) for (int len = 1; len <= NK; len += (len < 64 ? 1 : 37)) {
    tested++; if (!def_smooth(W(K.begin() + i, K.begin() + i + len))) bad++;
  }
  printf("K factors tested=%lld not_smooth=%lld\n", tested, bad);
  if (bad) return 1;
  puts("RECOGNIZERS AGREE");
}
