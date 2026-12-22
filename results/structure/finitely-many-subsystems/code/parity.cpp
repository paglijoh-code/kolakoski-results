// Remark 6.1 of NOTE.md: every word of length 400 that starts in K at some cut s, 100 <= s < 88000000,
// starts there also at a cut s' with P(s') of the other parity. (Then the same holds for every shorter word.)
// Law: counting of cuts in one prefix of K. Exact: words with equal hash are compared letter by letter.
// g++ -O2; about 10 seconds, 0.2 GB.
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <vector>
int main() {
  const long A = 100, B = 88000000; const int n = 400, bits = 22;
  std::vector<uint8_t> K; K.reserve(B + n + 4);          // K[i] is the letter after the cut i
  K = {1, 2, 2}; K.reserve(B + n + 4);
  for (long i = 2; (long)K.size() < B + n; i++) { uint8_t c = 3 - K.back(); for (int j = 0; j < K[i]; j++) K.push_back(c); }
  std::vector<int64_t> at(1L << bits, -1);               // a start of the word stored in this place
  std::vector<uint8_t> seen(1L << bits, 0);              // the parities of P(s) seen so far, as two bits
  const uint64_t m = 0x9E3779B97F4A7C15ULL; uint64_t h = 0, top = 1; int par = 0; long words = 0;
  for (int i = 1; i < n; i++) top *= m;
  for (long s = 0; s < A; s++) par ^= K[s] & 1;
  for (int i = 0; i < n; i++) h = h * m + K[A + i];
  for (long s = A; s < B; s++) {
    uint64_t q = (h ^ (h >> 29)) * 0xBF58476D1CE4E5B9ULL >> (64 - bits);
    while (at[q] >= 0 && memcmp(&K[at[q]], &K[s], n)) q = (q + 1) & ((1L << bits) - 1);
    if (at[q] < 0) { at[q] = s; if (++words > (3L << bits) / 4) { puts("table full"); return 1; } }
    seen[q] |= 1 << par;
    par ^= K[s] & 1;
    h = (h - K[s] * top) * m + K[s + n];
  }
  long one = 0;
  for (long q = 0; q < 1L << bits; q++) one += at[q] >= 0 && seen[q] != 3;
  printf("words of length %d with a start in [%ld, %ld): %ld; with only one parity of P(s): %ld\n", n, A, B, words, one);
}
