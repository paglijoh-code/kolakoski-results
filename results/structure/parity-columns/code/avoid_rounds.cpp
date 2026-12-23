// Appendix B of the note: the graphs of the strings of 12+j digits without twelve ones, trimmed.
// Output: j, number of vertices after trimming, number of rounds in which vertices are removed.
// A trimmed graph is given by its vertices alone: an edge exists if and only if both its ends do (Lemma B2).
// The vertex set is a bitmap, 64 strings (last 6 digits) per word; the first digit is the most significant bit.
// From 32 digits on, lists of strings are used.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <chrono>
using namespace std; typedef uint64_t u64; typedef uint32_t u32; typedef vector<u64> BM;
struct El{u64 m[6];}; static vector<El> el; static vector<u64> por; static unordered_map<u64,u32> id; static vector<uint8_t> pm; static int TOP;
static inline int act(u64 P,int y){int z=1,r=0; for(int d=5;d>=0;d--){int b=(y>>d)&1; r=2*r+(b^((P>>z)&1)); z=2*z+b;} return r;}
static u32 add(u64 P){auto it=id.find(P); if(it!=id.end())return it->second; El e; for(int d=0;d<6;d++){e.m[d]=0;int sh=32>>d; for(int z=0;z<(1<<d);z++)if((P>>((1<<d)|z))&1)e.m[d]|=(((u64)1<<sh)-1)<<(z*2*sh);} el.push_back(e);por.push_back(P);u32 k=el.size()-1;id[P]=k;return k;}
static u32 mul(u32 q,u32 p){u64 P=por[p],Q=por[q],R=0; for(int d=0;d<6;d++)for(int z=0;z<(1<<d);z++){int im=act(P,z<<(6-d))>>(6-d); R|=(((P>>((1<<d)|z))^(Q>>((1<<d)|im)))&1)<<((1<<d)|z);} return add(R);}
static inline u64 pull(u64 w,const El&e){for(int d=0;d<6;d++){int sh=32>>d;u64 t=((w>>sh)^w)&e.m[d];w^=t^(t<<sh);}return w;} // y -> w[s(y)]
static inline u64 push(u64 w,const El&e){for(int d=5;d>=0;d--){int sh=32>>d;u64 t=((w>>sh)^w)&e.m[d];w^=t^(t<<sh);}return w;} // image of the set w under s
struct GS{u32 g,s;}; static vector<GS> tb[3][32];
static unordered_map<u64,u32> mc; static u32 mulc(u32 q,u32 p){u64 k=((u64)q<<32)|p;auto it=mc.find(k);if(it!=mc.end())return it->second;u32 r=mul(q,p);if(mc.size()<3000000)mc[k]=r;return r;}
static GS cr1(int a,int L,u32 h){int b=(h>>(L-1))&1;u32 x=h&((1u<<(L-1))-1);const auto&t=tb[1+b][L-1];GS r=t[x];if(a==2){GS q=t[r.g];r.g=q.g;r.s=mulc(q.s,r.s);}r.g|=(u32)(1-b)<<(L-1);return r;}
static void init(int top){TOP=top; int T6[3][64]; vector<int> t[3];t[1]=t[2]={0};for(int j=1;j<=6;j++){vector<int> s[3];for(int a=1;a<=2;a++){s[a].resize(1<<j);for(int y=0;y<(1<<j);y++){int b=y>>(j-1),d=y&((1<<(j-1))-1);for(int k=0;k<a;k++)d=t[1+b][d];s[a][y]=((1-b)<<(j-1))|d;}}t[1]=s[1];t[2]=s[2];}
  for(int a=1;a<=2;a++)for(int y=0;y<64;y++)T6[a][y]=t[a][y];
  for(int a=1;a<=2;a++){u64 P=0;for(int d=0;d<6;d++)for(int z=0;z<(1<<d);z++){int y=z<<(6-d);if(((T6[a][y]^y)>>(5-d))&1)P|=(u64)1<<((1<<d)|z);}tb[a][0].push_back({0,add(P)});}
  for(int L=1;L<=top;L++)for(int a=1;a<=2;a++){tb[a][L].resize(1u<<L);for(u32 h=0;h<(1u<<L);h++)tb[a][L][h]=cr1(a,L,h);}
  mc.clear(); pm.resize(64*el.size());for(size_t e=0;e<el.size();e++)for(int y=0;y<64;y++)pm[64*e+y]=act(por[e],y);}
static u64 cross(int a,int l,u64 s){ if(l-6<=TOP){GS q=tb[a][l-6][s>>6];return ((u64)q.g<<6)|pm[64*q.s+(s&63)];} u64 b=s>>(l-1)&1,x=s&((1ull<<(l-1))-1);for(int k=0;k<a;k++)x=cross(1+b,l-1,x);return ((1-b)<<(l-1))|x;}
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
// for every block h of level L: f(h, image block, element steps) with one or two table steps
template<class F> static inline void step(int a,int L,u32 h,F f){ if(L<=TOP){GS q=tb[a][L][h];f(q.g,q.s,0xffffffffu);} else {u32 b=(h>>(L-1))&1,x=h&((1u<<(L-1))-1),hi=(1-b)<<(L-1);const auto&t=tb[1+b][L-1];GS q=t[x];if(a==1)f(hi|q.g,q.s,0xffffffffu);else{GS r=t[q.g];f(hi|r.g,q.s,r.s);}}}
int main(){ init(24); 
  BM A(64,~0ull); A[63]&=~(1ull<<63); vector<u64> list; bool sp=false;
  for(int l=12,j=1;j<=21;l++,j++){ int L=l-6; long rounds=0; u64 n=0;
    if(!sp){ BM in[2]; for(int c=0;c<2;c++){in[c].assign(1ull<<L,0); for(u32 h=0;h<(1u<<L);h++)if(A[h])step(1+c,L,h,[&](u32 g,u32 s,u32 r){u64 w=push(A[h],el[s]);if(r!=~0u)w=push(w,el[r]);in[c][g]|=w;}); }
      // round 1: t, g_{1+b}t and g_{2-b}^{-1}t alive
      BM B; bool ls=(l+1>=32); if(!ls)B.assign(2ull<<L,0);
      for(int b=0;b<2;b++)for(u32 h=0;h<(1u<<L);h++){u64 w=A[h]&in[1-b][h]; if(w)step(1+b,L,h,[&](u32 g,u32 s,u32 r){u64 q=A[g];if(r!=~0u)q=pull(q,el[r]);w&=pull(q,el[s]);}); if(!w)continue; u64 H=((u64)b<<L)|h; if(!ls)B[H]=w; else while(w){int z=__builtin_ctzll(w);w&=w-1;list.push_back((H<<6)|z);}}
      rounds=1; for(auto&x:in)BM().swap(x); A.swap(B); BM().swap(B); L++;
      if(!ls){ BM I(1ull<<L); u64 ch=1; while(ch){ ch=0;
          fill(I.begin(),I.end(),0); for(int a=1;a<=2;a++)for(u32 h=0;h<(1u<<L);h++)if(A[h])step(a,L,h,[&](u32 g,u32 s,u32 r){u64 w=push(A[h],el[s]);if(r!=~0u)w=push(w,el[r]);I[g]|=w;});
          // out condition into I first, so that the round is synchronous
          for(u32 h=0;h<(1u<<L);h++)if(A[h]){u64 o=0;for(int a=1;a<=2;a++)step(a,L,h,[&](u32 g,u32 s,u32 r){u64 q=A[g];if(r!=~0u)q=pull(q,el[r]);o|=pull(q,el[s]);}); I[h]&=o&A[h];} else I[h]=0;
          n=0; for(u32 h=0;h<(1u<<L);h++){ch|=A[h]^I[h];n+=__builtin_popcountll(I[h]);} if(ch)rounds++; A.swap(I); if(!n)break; } }
      else { sp=true; BM().swap(A); }
    } else { vector<u64> nl; auto al=[&](u64 x){return binary_search(list.begin(),list.end(),x);}; for(u64 b=0;b<2;b++)for(u64 t:list){ if(!al(cross(1+b,l,t)))continue; bool i=false; for(u64 q:list)if(cross(2-b,l,q)==t)i=true; if(i)nl.push_back((b<<l)|t);} list.swap(nl); rounds=1; }
    if(sp){ int m=l+1; size_t N=list.size(); vector<int> nb[2]; for(int a=1;a<=2;a++){nb[a-1].resize(N);for(size_t i=0;i<N;i++){u64 x=cross(a,m,list[i]);auto it=lower_bound(list.begin(),list.end(),x);nb[a-1][i]=(it!=list.end()&&*it==x)?it-list.begin():-1;}}
      vector<char> al(N,1),I(N); bool ch=N>0; while(ch){ch=false;fill(I.begin(),I.end(),0);for(size_t i=0;i<N;i++)if(al[i])for(int a=0;a<2;a++){int k=nb[a][i];if(k>=0&&al[k]){I[k]|=2;I[i]|=1;}} n=0;for(size_t i=0;i<N;i++){char q=al[i]&&I[i]==3;ch|=q!=al[i];al[i]=q;n+=q;} if(ch)rounds++;}
      vector<u64> nl; for(size_t i=0;i<N;i++)if(al[i])nl.push_back(list[i]); list.swap(nl); n=list.size(); }
    printf("%d %llu %ld\n",j,(unsigned long long)n,rounds); fflush(stdout); if(!n)break; } }
