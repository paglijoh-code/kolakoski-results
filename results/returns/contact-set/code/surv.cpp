// Exact sets A_n = {n-prefixes p : l_n(2,p) = 1} for n <= N; report U(A_n) and, for n=N, the number of
// distinct k-prefixes meeting A_N, and list them for small k.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  int N=atoi(argv[1]); int KL=atoi(argv[2]);
  vector<uint32_t> G[2]; vector<uint64_t> M[2];
  G[0]={0};G[1]={0}; M[0]={0}; M[1]={1};
  uint64_t p3=1;
  for(int n=1;n<=N;n++){ size_t h=1u<<(n-1); p3*=3;
    vector<uint32_t> g0(2*h),g1(2*h); vector<uint64_t> m0(2*h),m1(2*h);
    for(size_t u=0;u<h;u++){
      g0[u]=h|G[0][u]; g1[u]=h|G[0][G[0][u]];
      m0[u]=2*M[0][u]; uint64_t s=2*(M[0][u]+M[0][G[0][u]]); m1[u]=max(p3,s);
      g0[h+u]=G[1][u]; g1[h+u]=G[1][G[1][u]];
      m0[h+u]=2*M[1][u]; s=2*(M[1][u]+M[1][G[1][u]]); m1[h+u]=max(p3,s);
    }
    G[0].swap(g0);G[1].swap(g1);M[0].swap(m0);M[1].swap(m1);
    size_t cnt=0; for(size_t x=0;x<2*h;x++) cnt+=(M[1][x]==p3);
    printf("n=%d P(A_n)=%.6f count=%zu\n",n,(double)cnt/(2*h),cnt); fflush(stdout);
  }
  size_t S=(size_t)1<<N;
  for(int k=1;k<=N;k++){
    set<uint32_t> pre; for(size_t x=0;x<S;x++) if(M[1][x]==p3) pre.insert(x>>(N-k));
    printf("k=%d surviving k-prefixes=%zu",k,pre.size());
    if(k<=KL){ printf(" :"); for(uint32_t p:pre){ putchar(' '); for(int b=k-1;b>=0;b--) putchar(((p>>b)&1)?'2':'1'); } }
    printf("\n");
  }
}
