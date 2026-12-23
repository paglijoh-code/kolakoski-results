// P^r(2) for r <= 61 and H_j (H_0 = 2, H_(j+1) = P(H_j)+1).  Up to 4*10^8 by literal summation; beyond it P^(r+24)(2) = P^24(P^r(2)) with
// the lengths of depth-24 tiles, checked against literal summation where both reach.  Last line: the cut n with P(n) = 99012092371, by
// descent through the tiles; and the same descent for smaller targets, checked against literal summation.
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
int main(){ const u64 N=400000000; vector<uint8_t> K(N+3); K[1]=1;K[2]=K[3]=2; { u64 len=3; for(u64 r=3;len<N;r++) for(int i=0;i<K[r]&&len<N;i++) K[++len]=(r&1)?1:2; }
  vector<u64> o; u64 x=2,m=0,s=0; o.push_back(2); while(1){ if(x>N) break; while(m<x) s+=K[++m]; x=s; o.push_back(x); }
  size_t lit=o.size(); printf("literal: P^%zu(2) = %llu\n",lit-1,(unsigned long long)o.back());
  vector<vector<u32>> LL[2],FF[2]; vector<u32> L[2],F[2]; for(int a=0;a<2;a++){L[a]={1};F[a]={0};}                     // L: length after d expansions; F: new state on d levels
  for(int a=0;a<2;a++){LL[a].push_back(L[a]);FF[a].push_back(F[a]);}
  for(int d=1;d<=24;d++){ vector<u32> l[2],f[2]; for(int a=0;a<2;a++){l[a].resize(1u<<d);f[a].resize(1u<<d);} for(u32 q=0;q<(1u<<d);q++){ u32 v=q&1,t=q>>1,t1=F[v][t],t2=F[v][t1];
      l[0][q]=L[v][t]; l[1][q]=L[v][t]+L[v][t1]; f[0][q]=(1-v)|t1<<1; f[1][q]=(1-v)|t2<<1; } for(int a=0;a<2;a++){L[a].swap(l[a]);F[a].swap(f[a]); LL[a].push_back(L[a]);FF[a].push_back(F[a]);} }
  u32 c=0; u64 pos=0; m=0; int bad=0; for(size_t r=0;r+24<=61;r++){ while(m<o[r]){ int a=K[++m]-1; pos+=L[a][c]; c=F[a][c]; } if(r+24<lit) bad+=o[r+24]!=pos; else o.push_back(pos); }
  printf("tiles against literal: %d differ\n",bad); for(int r:{36,39,46,48,57,58,59,60,61}) printf("P^%d(2) = %llu\n",r,(unsigned long long)o[r]);
  printf("v = column of cut 2, 53 bits: "); for(int r=0;r<53;r++) printf("%d",(int)(o[r]&1)); puts("");
  u64 h=2; m=0;s=0; for(int j=0;j<=45&&h<=N;j++){ if(j==24||j==25||j==26||j>=34) printf("H_%d = %llu, P^%d(2) - H_%d = %llu\n",j,(unsigned long long)h,j+2,j,(unsigned long long)(o[j+2]-h)); while(m<h) s+=K[++m]; h=s+1; }
  // largest n with P(n) <= M: the number of level-1 letters before M.  Node: letter a, d further levels, state c on them.
  auto runs=[&](u64 M){ u64 p=0,n=0; u32 c=0; size_t i=1; while(p+LL[K[i]-1][24][c]<=M){ int a=K[i++]-1; p+=LL[a][24][c]; n+=LL[a][23][c&0x7fffff]; c=FF[a][24][c]; }
    for(int d=24;d>1;d--){ u32 v=c&1,t=c>>1; if(p+LL[v][d-1][t]<=M){ p+=LL[v][d-1][t]; n+=LL[v][d-2][t&((1u<<(d-2))-1)]; t=FF[v][d-1][t]; } c=t; }
    return make_pair(n,p==M); };
  int b2=0; u64 q=0; for(u64 n=1;n<=3000000;n++){ q+=K[n]; if(n%997==0){ auto r=runs(q); b2+= r.first!=n||!r.second; } }
  auto r=runs(99012092371ull); printf("cut n with P(n) = 99012092371: n = %llu, exact: %d (descent against literal summation: %d differ)\n",(unsigned long long)r.first,(int)r.second,b2);
}
