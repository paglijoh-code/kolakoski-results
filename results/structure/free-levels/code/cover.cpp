// The count of code/cover.py in C++, for strings of 24 bits (free-levels, Section 6.6, after Proposition F).
// Usage: cover D [D ...].  For D = 24: about 100 seconds, about 200 MB.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef std::vector<uint32_t> Table;

int main(int argc, char **argv) {
    for (int q = 1; q < argc; q++) {
        int D = atoi(argv[q]);
        Table a(1, 0), b(1, 0);                  // actions of the letters 1 and 2 on strings of D bits
        for (int d = 0; d < D; d++) {
            uint32_t h = a.size();
            Table A(2 * h), B(2 * h);
            for (uint32_t i = 0; i < h; i++) {
                A[i] = h + a[i];
                A[h + i] = b[i];
                B[i] = h + a[a[i]];
                B[h + i] = b[b[i]];
            }
            a.swap(A);
            b.swap(B);
        }
        const int L = 70;                        // rows of the smooth word, as in cover.py
        std::vector<int> let(L + 1);
        std::vector<int64_t> left(L + 1);
        for (int j = 0; j <= L; j++) let[j] = (j * j / 3) & 1;
        for (int j = 0; j < L; j++) left[j] = let[j + 1] + 1;
        left[L] = (int64_t)1 << 60;
        uint64_t total = (uint64_t)2 << D, count = 0, n = 0;
        std::vector<uint64_t> seen(total / 64 + 1, 0);
        uint32_t s = 0;
        for (; n < 4000000000ull; n++) {
            int y = let[0];
            uint64_t k = 2 * (uint64_t)s + y;
            if (!(seen[k >> 6] >> (k & 63) & 1)) {
                seen[k >> 6] |= (uint64_t)1 << (k & 63);
                if (++count == total) { n++; break; }
            }
            s = y ? b[s] : a[s];
            int j = 0;
            while (--left[j] == 0) let[j++] ^= 1;
            while (j-- > 0) left[j] = let[j + 1] + 1;
        }
        printf("D=%d: %llu of %llu pairs (string of %d bits, next letter) in %llu letters\n", D,
               (unsigned long long)count, (unsigned long long)total, D, (unsigned long long)n);
        fflush(stdout);
    }
}
