// Remark 8.2: the least depth D(t) from which every tile over 2 has two cuts whose phases of depth t + 1
// agree in exactly t bits.  g++ -O3 -std=c++17 exact_forks.cpp ; ./a.out t [2|3 [limit]]
// List A: all strings of j + t + 1 bits for which the tile of depth j over the large letter b has no such pair of
// cuts, end cuts included; list B: the same for the letter 1.  The first j bits are the first letters of the j
// expansions, the last t + 1 bits the phase at the left end.  The last two bits are free (a flip of one of them
// commutes with every crossing), so one string of four is stored, with its image under the crossing of the letter.
// Output: b, t, j, |A|, |B|, first string of A.  Two consecutive empty lists A end the search for b = 2.
// The survivors of the last nonempty row go to standard error.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

using namespace std;
using U = uint64_t;
struct State { U key, next; };
using List = vector<State>;

// Encode 1 as zero, b as one. The first digit is most significant.
string word(U w, int n, int b) {
    string s;
    while (n--) s += ((w>>n)&1) ? '0'+b : '1';
    return s;
}

string expand(U w, int n, int b) {
    string tile(1,'0'+b), out;
    while (n--) {
        int i = (w>>n)&1;
        out.clear();
        for (char c : tile) {
            out.append(c-'0','0'+(i ? b : 1));
            i ^= 1;
        }
        tile.swap(out);
    }
    return tile;
}

int main(int argc, char **argv) {
    int t = argc > 1 ? atoi(argv[1]) : 0;
    int b = argc > 2 ? atoi(argv[2]) : 2;
    int limit = argc > 3 ? atoi(argv[3]) : (b == 2 ? 32 : 5);
    int h = t+1;
    if (t < 1 || t > 16 || (b != 2 && b != 3) || limit < 0 || limit > 40)
        return 1;
    U mask = (U(1)<<h)-1;
    // G[a] crosses one letter (a=0 for 1 and a=1 for b).
    vector<int> G[2] = {{0},{0}};
    for (int r = 0; r < h; ++r) {
        vector<int> next[2];
        for (int a : {0,1})
            for (int i : {0,1})
                for (int v = 0; v < 1<<r; ++v) {
                    int u = v;
                    for (int j = 0; j < (a ? b : 1); ++j) u = G[i][u];
                    next[a].push_back(((1-i)<<r)+u);
                }
        for (int a : {0,1}) G[a].swap(next[a]);
    }
    List A,B;
    for (U u = 0; u <= mask; u += 4) {
        A.push_back({u,U(G[1][u])});
        B.push_back({u,U(G[0][u])});
    }
    vector<int> seen(1<<t,-1), touched;
    int empty = 0;
    vector<U> last;
    int lastJ = -1;
    for (int j = 0; j <= limit; ++j) {
        int n = j+h;
        printf("%d %d %d %zu %zu %s\n",b,t,j,A.size()*4,B.size()*4,
               A.empty() ? "-" : word(A.front().key,n,b).c_str());
        fflush(stdout);
        if (!A.empty()) {
            lastJ = j;
            last.clear();
            if (A.size() <= 100000)
                for (auto s : A) last.push_back(s.key);
        }
        empty = A.empty() ? empty+1 : 0;
        if (empty >= 2) {
            for (U z : last)
                fprintf(stderr,"%d %d %s\n",t,lastJ,word(z,lastJ+h,b).c_str());
            return 0;
        }
        if (j == limit) break;
        List C,D;
        D.reserve(A.size()+B.size());
        for (int i : {0,1}) {
            const List &L = i ? A : B;
            U prev = ~U(0);
            string tile;
            for (auto s : L) {
                U z = (U(i)<<n)+s.key;
                // A single 1 expands to one copy of its first digit.
                D.push_back({z,(U(1-i)<<n)+s.next});
                // The big letter expands to b copies. Reject if any fails.
                U u = s.next;
                bool ok = true;
                for (int k = 1; k < b; ++k) {
                    U target = u&~U(3);
                    auto it = lower_bound(L.begin(),L.end(),target,
                                          [](State a,U v){return a.key<v;});
                    if (it == L.end() || it->key != target) {
                        ok = false;
                        break;
                    }
                    u = it->next^(u&3);
                }
                if (!ok) continue;
                // Test cross-child collisions by reading every cut in order.
                U prefix = z>>h;
                if (prefix != prev) {
                    tile = expand(prefix,j+1,b);
                    prev = prefix;
                }
                for (int v : touched) seen[v] = -1;
                touched.clear();
                int x = z&mask;
                seen[x>>1] = x;
                touched.push_back(x>>1);
                for (char c : tile) {
                    x = G[c!='1'][x];
                    int k = x>>1;
                    if (seen[k] >= 0 && seen[k] != x) {
                        ok = false;
                        break;
                    }
                    seen[k] = x;
                    touched.push_back(k);
                }
                if (ok) {
                    U end = (U(1-i)<<n)+u;
                    assert((end&mask) == U(x));
                    C.push_back({z,end});
                }
            }
        }
        A.swap(C);
        B.swap(D);
    }
    return b == 3 ? 0 : 2;
}
