// Lemma 5 of the note on parity columns.  For targets t of q digits: is there a string 1^p v (v of f digits), from which NO path of exactly
// n=p+f-q steps of sigma and R gives t? (n steps; strings with the first digit first) Bitmaps of bad strings, 64 strings (last 6 digits) per word.
// usage: force_ones q p f l tfirst tlast [global]   recursion to length l, then p+f-l steps along the row word.
// "global": only the bad-set counts at each length up to l (no forced prefix).
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <unordered_map>
#include <chrono>
using namespace std; typedef uint64_t u64; typedef uint32_t u32; typedef vector<int> W;
static int T6[3][64];
struct El{u64 m[6];}; static vector<El> el; static vector<u64> por; static unordered_map<u64,u32> id;
static inline int act(u64 P,int y){int z=1,r=0; for(int d=5;d>=0;d--){int b=(y>>d)&1; r=2*r+(b^((P>>z)&1)); z=2*z+b;} return r;}
static u32 add(u64 P){auto it=id.find(P); if(it!=id.end())return it->second; El e; for(int d=0;d<6;d++){e.m[d]=0;int sh=32>>d; for(int z=0;z<(1<<d);z++)if((P>>((1<<d)|z))&1)e.m[d]|=(((u64)1<<sh)-1)<<(z*2*sh);}
  el.push_back(e);por.push_back(P);u32 k=el.size()-1;id[P]=k;return k;}
static u32 mul(u32 q,u32 p){ // q after p
  u64 P=por[p],Q=por[q],R=0; for(int d=0;d<6;d++)for(int z=0;z<(1<<d);z++){int y=z<<(6-d); int im=act(P,y)>>(6-d); R|=(((P>>((1<<d)|z))^(Q>>((1<<d)|im)))&1)<<((1<<d)|z);} return add(R);}
static inline u64 pull(u64 w,const El&e){ for(int d=0;d<6;d++){int sh=32>>d; u64 t=((w>>sh)^w)&e.m[d]; w^=t^(t<<sh);} return w;}
static vector<uint8_t> pm; // pm[64*e+y]: action of element e
struct GS{u32 g,s;}; static vector<GS> tb[3][30]; // tb[a][L][h]: image of h and section on the last 6 digits
static inline GS cr(int a,int L,u32 h){ // crossing at level L from the tables of level L-1
  int b=(h>>(L-1))&1; u32 x=h&((1u<<(L-1))-1); const auto&t=tb[1+b][L-1]; GS r=t[x]; if(a==2){GS r2=t[r.g]; r.g=r2.g; r.s=mul(r2.s,r.s);} r.g|=(u32)(1-b)<<(L-1); return r;}
int main(int c,char**v){ int q=atoi(v[1]),p=atoi(v[2]),f=atoi(v[3]),l=atoi(v[4]),t0=atoi(v[5]),t1=atoi(v[6]); bool glob=c>7; int LT=l-6;
  { vector<int> t[3]; t[1]=t[2]={0}; for(int j=1;j<=6;j++){vector<int> s[3];for(int a=1;a<=2;a++){s[a].resize(1<<j);for(int y=0;y<(1<<j);y++){int b=y>>(j-1),d=y&((1<<(j-1))-1);for(int k=0;k<a;k++)d=t[1+b][d];s[a][y]=((1-b)<<(j-1))|d;}} t[1]=s[1];t[2]=s[2];}
    for(int a=1;a<=2;a++)for(int y=0;y<64;y++)T6[a][y]=t[a][y]; }
  for(int a=1;a<=2;a++){u64 P=0; for(int d=0;d<6;d++)for(int z=0;z<(1<<d);z++){int y=z<<(6-d); if(((T6[a][y]^y)>>(5-d))&1)P|=(u64)1<<((1<<d)|z);} for(int y=0;y<64;y++)if(act(P,y)!=T6[a][y]){puts("portrait");return 1;} tb[a][0].push_back({0,add(P)});}
  auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}; double s0=now();
  for(int L=1;L<LT;L++)for(int a=1;a<=2;a++){tb[a][L].resize(1u<<L);for(u32 h=0;h<(1u<<L);h++)tb[a][L][h]=cr(a,L,h);}
  int st=p+f-l; vector<vector<GS>> C; W w; const int K=8; u32 nb=0,base=0; if(!glob){ if(st<1||st>p||f<6){puts("range");return 1;}
    w={2}; for(int j=1;j<st;j++){W o;int k=2;for(int a:w){for(int i=0;i<a;i++)o.push_back(k);k=3-k;}o.push_back(k);w=o;} // w_st for the colours 1^st
    nb=1u<<(f-6); base=((1u<<(p-st))-1)<<(f-6); C.resize(K); for(auto&x:C)x.resize(nb);
    for(u32 h=0;h<nb;h++){GS r{base|h,0};bool first=true;for(int i=0;i<K;i++){GS n=cr(w[i],LT,r.g); if(!first)n.s=mul(n.s,r.s); first=false; r=n; C[i][h]=r;}} }
  printf("q=%d p=%d f=%d l=%d steps n=%d, cuts %zu, 6-digit elements %zu\n",q,p,f,l,p+f-q,w.size()+1,el.size()); fflush(stdout);
  pm.resize(64*el.size()); for(size_t e=0;e<el.size();e++)for(int y=0;y<64;y++)pm[64*e+y]=act(por[e],y);
  vector<u64> A(1ull<<LT),B(1ull<<LT); long tot=0; int badt=0;
  for(int t=t0;t<t1;t++){ int L=q-6; for(u32 h=0;h<(1u<<L);h++)A[h]=~0ull; A[t>>6]&=~(1ull<<(t&63));
    for(;L<LT;L++){ for(int b=0;b<2;b++){const auto&x=tb[1+b][L];u64*o=&B[(u64)b<<L];for(u32 h=0;h<(1u<<L);h++){u64 y=A[h]; if(y)y&=pull(A[x[h].g],el[x[h].s]); o[h]=y;}} A.swap(B);
      if(glob){u64 n=0;for(u64 h=0;h<(2ull<<L);h++)n+=__builtin_popcountll(A[h]);printf(" %d:%llu",L+7,(unsigned long long)n);if(!n)break;} }
    if(glob){puts("");continue;}
    long sv=0,first=0; for(u32 h=0;h<nb;h++){u64 y=A[base|h]; for(int i=0;y&&i<K;i++)y&=pull(A[C[i][h].g],el[C[i][h].s]);
      while(y){int z=__builtin_ctzll(y);y&=y-1; first++; u32 H=C[K-1][h].g;int d=pm[64*C[K-1][h].s+z]; bool bad=true; const u32 mk=(1u<<(LT-1))-1;
        for(size_t i=K;bad&&i<w.size();i++){u32 b=H>>(LT-1),x=H&mk; const GS*tt=tb[1+b][LT-1].data(); for(int k=0;k<w[i];k++){GS q=tt[x];x=q.g;d=pm[64*q.s+d];} H=x|((1-b)<<(LT-1)); bad=(A[H]>>d)&1;} sv+=bad;}}
    tot+=sv; if(sv)badt++; if(sv||t==t0)printf("target %d: after %d cuts %ld, not reached from %ld strings\n",t,K+1,first,sv),fflush(stdout);
  }
  printf("targets %d..%d: %d not always reached, %ld strings\n",t0,t1-1,badt,tot); }
