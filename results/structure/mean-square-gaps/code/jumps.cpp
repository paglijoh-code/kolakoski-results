// P^i(x) for 0 <= i <= A+1 and all cuts 0 <= x <= P^{J+1}(2), by jumps, without storing K up to the largest values.
// Usage: jumps A B J > cuts.txt     lines "i x P^i(x)"; needs A+2 >= 2B, B <= 27, J <= 26. 64-bit Linux or Mac.
// A table gives, for each letter and each column of B digits, the length after B expansions and the column at the right end;
// so P^B(m) is accumulated letter by letter, and K is read only up to level J+A+2-B. Each P^{k+1}(x) is found from P^k(x)
// directly, and P^{k+B}(x) by a jump; where both give a value they are compared.
#undef NDEBUG
#include <cassert>
#include <functional>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <queue>
#include <tuple>
#include <vector>
using namespace std;
using U=uint32_t;
using L=unsigned long;
static_assert(sizeof(L)==8);
struct Map { U next[2], len[2]; };

vector<Map> jump(int B) {
    // A table for both letter images. First directive digit in the low bit.
    vector<Map> t(1,Map{{0,0},{1,1}});
    for(int b=1;b<=B;++b){
        vector<Map> u(1u<<b);
        for(U x=0;x<u.size();++x){
            U i=x&1,v=x>>1,w=t[v].next[i];
            u[x]={{1-i+2*w,1-i+2*t[w].next[i]},
                  {t[v].len[i],t[v].len[i]+t[w].len[i]}};
        }
        t.swap(u);
    }
    return t;
}

// Return A+2 rows, row i is P^i at all cuts 0..size.
vector<vector<L>> iterate(int A,int B,int size){
    assert(A+2>=2*B);
    auto t=jump(B);
    vector<vector<L>> p(A+2,vector<L>(size+1));
    using Query=tuple<L,int,int>;
    priority_queue<Query,vector<Query>,greater<Query>> pending;
    for(int x=1;x<=size;++x){
        p[0][x]=x;
        pending.emplace(x,0,x);
    }
    // Each source x carries one pending query P^k(x). Process the queries
    // in order while streaming K, P(m), and P^B(m) for m=1,2,...
    vector<L> K(1,6); // K[0..2]=122, subtract 1
    auto letter=[&](L i){return U((K[i>>6]>>(i&63))&1);};
    L run=2,end=3,sum=0,total=0;
    U y=0;
    for(L m=1;!pending.empty();++m){
        if(m>end){
            U len=1+letter(run);
            while(len--){
                if(!(end&63))K.push_back(0);
                K[end>>6]|=(run&1)<<(end&63);
                ++end;
            }
            ++run;
        }
        U i=letter(m-1);
        sum+=1+i;
        total+=t[y].len[i];
        y=t[y].next[i];
        while(!pending.empty() && get<0>(pending.top())==m){
            auto [cut,k,x]=pending.top();
            pending.pop();
            assert(cut==p[k][x]);
            assert(!p[k+1][x]||p[k+1][x]==sum);
            p[k+1][x]=sum;
            p[k+B][x]=total;
            if(k+B<=A) pending.emplace(sum,k+1,x);
        }
        if(m%500000000==0)fprintf(stderr,"cut %lu pending %zu\n",m,pending.size());
    }
    fprintf(stderr,"final cut %lu, target %lu\n",end,p[A+1][size]);
    for(auto &row:p)
        for(int x=1;x<=size;++x)assert(row[x]>row[x-1]);
    return p;
}
int main(int argc,char **argv){
    if(argc!=4)return 1;
    int A=atoi(argv[1]),B=atoi(argv[2]),J=atoi(argv[3]);
    if(B<1 || B>27 || A<0 || A>60 || A+2<2*B || J<0 || J>26 ||
       J+A+2>78 || J+A+2-B>53)return 1;
    vector<U> q={0,1,3,5}; U run=3, size=2;
    for(int j=0;j<=J;++j){
        size=q[size];
        while(q.size()<=size){
            U d=2-run%2,len=q[run]-q[run-1];
            while(len--)q.push_back(q.back()+d);
            ++run;
        }
    }
    fprintf(stderr,"size %u\n",size);
    auto p=iterate(A,B,size);
    for(int i=0;i<=A+1;++i)
        for(U x=0;x<=size;++x)
            printf("%d %u %lu\n",i,x,p[i][x]);
}
