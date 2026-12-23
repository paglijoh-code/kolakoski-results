// cut2_heights.cpp: agreement of the columns c(s), 3 <= s < N, with v = c(2).  Method: heights.
// Bit j of c(s) is bit j-h of c(P^h(s)).  So c(s) agrees with v on t+h bits  iff  s,...,P^(h-1)(s) have the parities v_0..v_(h-1)
// and c(P^h(s)) agrees with S^h v on t bits.  K is stored literally up to P^HM(N); every cut M there gets its first t bits by a
// table of t levels; hits at height h are pulled back through run ends (rank in the stored word), with the parity test at each step.
// v itself: direct iteration of P on the stored word.  No table of more than t = 20 levels, no column of more than t bits.
//   g++ -O2 -march=native -o cut2_heights cut2_heights.cpp && ./cut2_heights 100000000 9      (2.5 minutes, 0.6 GB)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std; typedef uint64_t u64; typedef uint32_t u32;
static const int t = 20;
static vector<u64> W; static vector<u64> cum;                 // W: bit m-1 set iff K_m = 2; cum[i] = number of 2s in words < i
static inline int two(u64 m) { return W[(m-1)>>6] >> ((m-1)&63) & 1; }                  // K_m = 1 + two(m)
static u64 P(u64 m) { u64 q=m>>6, r=m&63; return m + cum[q] + (r ? __builtin_popcountll(W[q] & ((1ull<<r)-1)) : 0); }
static u32 slow(int a, u32 x, int n) { if(!n) return 0; u32 b=x&1, s=x>>1; for(int i=0;i<a;i++) s=slow(1+b,s,n-1); return (1-b)|(s<<1); }
static u64 inv(u64 M, u64 hi) { u64 lo=0; while(lo<hi){ u64 k=(lo+hi)/2; if(P(k)<M) lo=k+1; else hi=k; } return P(lo)==M ? lo : 0; } // P^-1 or 0
int main(int c, char**w) {
  u64 N = strtoull(w[1],0,10); int HM = atoi(w[2]);
  u64 L = N; for(int i=0;i<HM;i++) L = L*3/2 + 1000 + L/2000; L += 64;
  W.assign(L/64+2,0);                                        // direct generation: run r has length K_r and letter 1 (r odd), 2 (r even)
  { u64 len=0; for(u64 r=1; len<L; r++) { int l = r==1?1 : r==2?2 : 1+two(r); for(int i=0;i<l && len<L;i++){ if(!(r&1)) W[len>>6]|=1ull<<(len&63); len++; } } }
  cum.assign(W.size()+1,0); for(size_t i=0;i<W.size();i++) cum[i+1]=cum[i]+__builtin_popcountll(W[i]);
  vector<u64> top(HM+1); top[0]=N-1; for(int h=1;h<=HM;h++) top[h]=P(top[h-1]);
  if(top[HM]>L){puts("range");return 1;}
  int v[64]; int nv=0; for(u64 m=2;nv<64;m=P(m)){ v[nv++]=m&1; if(m*2>=L) break; }
  printf("v (%d bits) = ",nv); for(int i=0;i<nv;i++) printf("%d",v[i]); puts("");
  printf("K stored to %llu; cuts s < %llu; P^h(N-1):",(unsigned long long)L,(unsigned long long)N); for(auto x:top) printf(" %llu",(unsigned long long)x); puts("");
  if(nv<t+HM){puts("v too short");return 1;}
  vector<u32> T[2]; for(int a=0;a<2;a++) T[a].resize(1u<<t);
  { vector<u32> A(1,0),B(1,0); for(int n=1;n<=t;n++){ vector<u32> C(1u<<n),D(1u<<n);
      for(u32 x=0;x<(1u<<n);x++){ u32 b=x&1,s=x>>1; auto&Q=b?B:A; C[x]=(1-b)|(Q[s]<<1); D[x]=(1-b)|(Q[Q[s]]<<1);} A.swap(C);B.swap(D);} T[0]=A;T[1]=B; }
  for(u32 i=0;i<200;i++){ u32 x=(i*2654435761u)>>(32-t); if(T[0][x]!=slow(1,x,t)||T[1][x]!=slow(2,x,t)){puts("table");return 1;} }
  u32 mask=(1u<<t)-1; vector<u32> tg(HM+1); for(int h=0;h<=HM;h++) for(int i=0;i<t;i++) tg[h]|=(u32)v[h+i]<<i;
  vector<vector<u64>> hit(HM+1); u32 x=0; u64 ctl=0,bad=0;
  // agreement 16..19 needs the plain column: counted at height 0
  vector<u64> cnt(80,0), at(80,0);
  for(u64 M=1; M<=top[HM]; M++) {
    x=T[two(M)][x];
    if(M<N && M>=3){ u32 z=(x^tg[0])&mask; int k=z?__builtin_ctz(z):t; if(k<t){cnt[k]++; if(!at[k]) at[k]=M;} }
    for(int h=0;h<=HM;h++) if(x==tg[h] && M<=top[h]) hit[h].push_back(M);
    if(M%9973==0){ u64 m=M; for(int j=0;j<t && m<=top[HM]; j++){ ctl++; bad += (m&1)!=((x>>j)&1); m=P(m);} }
  }
  printf("control: %llu table bits compared with direct iteration of P, %llu differ\n",(unsigned long long)ctl,(unsigned long long)bad);
  vector<vector<u64>> S(HM+1);
  for(int h=0;h<=HM;h++){ for(u64 M:hit[h]){ u64 m=M; bool ok=true; for(int i=h-1;i>=0&&ok;i--){ m=inv(m,m); ok = m && (int)(m&1)==v[i]; } if(ok && m>=3) S[h].push_back(m); }
    printf("agreement >= %d bits: %zu cuts 3 <= s < N",t+h,S[h].size()); if(S[h].size()<=12) for(u64 s:S[h]) printf("  %llu(after %d)",(unsigned long long)s,1+two(s)); puts("");
    if(h && !includes(S[h-1].begin(),S[h-1].end(),S[h].begin(),S[h].end())){puts("NOT NESTED");return 1;} }
  printf("exact agreement k, k = 16..%d:",t+HM-1); for(int k=16;k<t;k++) printf(" %llu",(unsigned long long)cnt[k]); for(int h=0;h<HM;h++) printf(" %zu",S[h].size()-S[h+1].size()); printf(" ; >= %d: %zu\n",t+HM,S[HM].size());
  for(u64 s:{82452ull,367362ull}) if(s<N){ u64 p=s,q=2; int k=0; while((p&1)==(q&1)){ k++; p=P(p); q=P(q); if(p>L){k=-1;break;} }
    printf("cut %llu: agreement %d by direct iteration, letters before it %d%d\n",(unsigned long long)s,k,1+two(s-1),1+two(s)); }
}
