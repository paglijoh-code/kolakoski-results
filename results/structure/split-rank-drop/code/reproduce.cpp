#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

using namespace std;
struct Result {
    int rank;
    array<uint64_t,4> pairs{};
};

// E[p] is the least end such that W[p:end) has rank >= s. n+1 means none.
// Build the entire next layer using a fresh LCP scan on each diagonal.
Result measure(string_view W, bool count) {
    const int n = W.size(), inf = n + 1;
    Result result{-1};
    vector<int> parity(n+1), E(n+1, inf);
    for (int i=0; i<n; ++i)
        parity[i+1] = parity[i] ^ (W[i]=='1' ? 2 : 1);
    for (int p=n-2; p>=0; --p)
        E[p] = W[p]!=W[p+1] ? p+2 : E[p+1];

    for (int s=0; E[0]<=n; ++s) {
        result.rank = s;
        // For each p and nonzero return, record the least end of a
        // qualifying second copy. Then extend the container to the left.
        vector<array<int,3>> best(n+1, {inf,inf,inf});
        for (int gap=1; gap<n; ++gap) {
            int match=0;
            for (int p=n-gap-1; p>=0; --p) {
                match = W[p]==W[p+gap] ? match+1 : 0;
                if (p+match < E[p]) continue;
                int d = parity[p] ^ parity[p+gap];
                if (count && s==3) ++result.pairs[d];
                if (d) best[p][d-1] = min(best[p][d-1], E[p]+gap);
            }
        }
        for (int p=n-1; p>=0; --p) {
            for (int d=0; d<3; ++d)
                best[p][d] = min(best[p][d], best[p+1][d]);
            auto [a,b,c] = best[p];
            // In F_2^2, distinct nonzero vectors are independent.
            E[p] = min({max(a,b), max(a,c), max(b,c)});
        }
    }
    return result;
}

int main() {
    // K[0:a) contains sites 1 through a. Run indices are zero based.
    string K="122";
    int run=2;
    array<int,26> a{};
    a[0]=2;
    for (int i=0; i<=24; ++i) {
        int sum=0;
        for (int j=0; j<a[i]; ++j) sum += K[j]-'0';
        a[i+1] = sum;
        while (run<a[i+1] && int(K.size())<a[i+1]) {
            assert(run<int(K.size()));
            K.append(K[run]-'0', run%2 ? '2':'1');
            ++run;
        }
    }
    K.resize(a[25]);
    auto word = [&](int i, int j) {
        return string_view(K).substr(a[i], a[j+1]-a[i]);
    };
    cout << "row a_i a_(i+1) length rank rank_with_previous pairs_00 pairs_01 pairs_10 pairs_11 total\n";
    for (int i=0; i<=24; ++i) {
        Result row = measure(word(i,i), i>=21);
        cout << i << ' ' << a[i] << ' ' << a[i+1] << ' ' << a[i+1]-a[i] << ' ' << row.rank;
        if (i) cout << ' ' << measure(word(i-1,i),false).rank;
        else cout << " -";
        if (i>=21) {
            uint64_t total=0;
            for (auto x:row.pairs) {cout << ' ' << x; total+=x;}
            cout << ' ' << total;
        } else cout << " - - - - -";
        cout << endl;
    }
}
