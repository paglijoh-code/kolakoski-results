// scan34.cpp (second program): walk over the cuts M of K with the first 34 bits of the column C(M) = (P^j(M) mod 2)_j, in pieces.
// Logged: all M whose column agrees on >= 23 bits with one of 16 targets: 0^inf, and S^k v, k = 0..14, where v = C(2) and S is the shift.
// Then evaluate.py uses: C(m) has >= 34+h leading zeros  iff  m, P(m), .., P^(h-1)(m) are even and C(P^h(m)) has >= 34 leading zeros.
// Pieces: a file with lines "start state_hex end expected_hex".  A start state other than that of cut 0 is only a guess;
// evaluate.py accepts the walk if the end state of each piece is the start state of the next one.
// Levels 0..16 by a table of flips, levels 17..24 and 25..33 by lines of 32 and 64 bytes: the line depends on the letter and the levels
// below, the bits inside it on the levels in between.  Four walks run side by side in each thread.
// Build:  g++ -O3 -march=native -fopenmp -o scan34 scan34.cpp      (AVX-512 VBMI is used if present; otherwise plain code, slower)
// Run:    ./scan34 pieces.txt outdir [threads]       ./scan34 test N       about 2.3 GB; a stopped run continues from outdir/piece*.ck
#include <immintrin.h>
#include <sys/mman.h>
#include <omp.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <random>
#include <algorithm>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std; typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8; typedef uint16_t u16;
static const char *V53 = "01110110011010011111010111100010010011110111110100010";   // col(2), printed by orbit.cpp (prefix sums)
static const int LV = 34;
static u64 slow(int a, u64 x, int n) { if(!n) return 0; u64 b=x&1, s=x>>1; while(a--) s=slow(1+b,s,n-1); return (1-b)|(s<<1); }
// ---- flips of levels 0..n of the step over letter a (index (a-1)+2x, x = levels 0..n-1)
static vector<u32> flips(int n) {
  vector<u32> F(2,1);
  for(int k=1;k<=n;k++){ vector<u32> G((size_t)2<<k); u32 mk=(1u<<(k-1))-1;
    for(u32 x=0;x<(1u<<k);x++){ u32 v=x&1,s=x>>1,f=F[v+2*s],g=F[v+2*((s^f)&mk)]; G[2*(size_t)x]=1|f<<1; G[2*(size_t)x+1]=1|(f^g)<<1; }
    F.swap(G); }
  return F; }
// ---- lines: levels j+1 .. j+nl for the address (letter, levels 0..j-1); inside a line level j+1+i sits at bit 2^i-1+(X mod 2^i), X = levels j..
static inline int gb(const u8*p,u32 i){ return p[i>>3]>>(i&7)&1; }
static void comp(u8*o,const u8*A,const u8*B,int f0,int nl,int by){       // o = A xor (B read at the moved address)
  u8 r[64]; memcpy(r,A,by); u16 Y[256]; Y[0]=0;
  for(int i=0;i<nl;i++){ u32 h=1u<<i;
    for(u32 X=0;X<h;X++) r[(h-1+X)>>3]^= gb(B,h-1+Y[X])<<((h-1+X)&7);
    if(i+1<nl) for(u32 X=0;X<h;X++){ int f = i==0 ? f0 : gb(A,(h>>1)-1+(X&((h>>1)-1))); u16 y=Y[X]; Y[X+h]=y|((1^f)<<i); Y[X]=y|(f<<i); } }
  memcpy(o,r,by); }
static u8* big(size_t n){ void*p=mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); if(p==MAP_FAILED){perror("mmap");exit(1);} 
#ifdef MADV_HUGEPAGE
  madvise(p,n,MADV_HUGEPAGE);
#endif
  return (u8*)p; }
static const vector<u32>*NS; static int NSn;                          // flips(NSn)
static void second(u8*o,const u8*L,u32 x,int j,int nl,int by){        // line of (letter 2, x) at address length j, from the table L of length j-1
  u32 v=x&1,s=x>>1; u32 f=(*NS)[v+2*(size_t)s]; u32 s2=(s^f)&((1u<<(j-1))-1);
  comp(o,L+(size_t)by*(v+2*(size_t)s),L+(size_t)by*(v+2*(size_t)s2),f>>(j-1)&1,nl,by); }
static u8* lines(int J,int nl,int by,bool half){                      // half: first half = table of length J-1 (= letter 1), second half = letter 2
  u8*L=big(2*by); size_t sz=2*by;
  for(int a=0;a<2;a++) for(int i=0;i<nl;i++) for(u32 X=0;X<(1u<<i);X++) if(((slow(a+1,X,1+i+1)^X)>>(1+i))&1) L[a*by+(((1u<<i)-1+X)>>3)]|=1<<(((1u<<i)-1+X)&7);
  for(int j=1;j<=J;j++){ bool last=half&&j==J; size_t n=(size_t)1<<j; u8*Q;
    if(j==J-1&&half) Q=big(4*n*by); else if(last) Q=L; else Q=big(2*n*by);
    #pragma omp parallel for schedule(static) num_threads(2)
    for(size_t x=0;x<n;x++){ if(last) second(L+(n+x)*by,L,x,j,nl,by); else { memcpy(Q+2*x*by,L+x*by,by); second(Q+(2*x+1)*by,L,x,j,nl,by);} }
    if(!last){ munmap(L,sz); L=Q; sz=(j==J-1&&half?4:2)*n*by; } }
  return L; }
struct Tile { u64 w[8]; u16 len, nx; };
static vector<Tile> tiles; static vector<u8> base; static u64 Cb;
static vector<u16> f16; static u8 *L2,*L3;
static u32 tg[16]; static u64 tg34[16];
#if defined(__AVX512VBMI__) && defined(__AVX512VL__) && defined(__AVX512BW__) && !defined(PLAIN)
#define VEC 1
static __m128i ix2[128],mk2[128],ix3[256],mk3[256];
static void mkidx(){ for(int X=0;X<256;X++){ u8 a[16]={0},b[16]={0},c[16]={0},d[16]={0};
    for(int i=0;i<9;i++){ int n=(1<<i)-1+(X&((1<<i)-1)); a[i]=n>>3; b[i]=1<<(n&7); if(i<8){c[i]=a[i];d[i]=b[i];} }
    ix3[X]=_mm_loadu_si128((__m128i*)a); mk3[X]=_mm_loadu_si128((__m128i*)b); if(X<128){ix2[X]=_mm_loadu_si128((__m128i*)c); mk2[X]=_mm_loadu_si128((__m128i*)d);} } }
static inline u32 fl2(size_t i,u32 X){ return _mm_test_epi8_mask(_mm256_castsi256_si128(_mm256_permutexvar_epi8(_mm256_castsi128_si256(ix2[X]),_mm256_load_si256((__m256i*)(L2+32*i)))),mk2[X]); }
static inline u32 fl3(size_t i,u32 X){ return _mm_test_epi8_mask(_mm512_castsi512_si128(_mm512_permutexvar_epi8(_mm512_castsi128_si512(ix3[X]),_mm512_load_si512(L3+64*i))),mk3[X]); }
static inline bool hit(u32 x){ return _mm512_cmpeq_epi32_mask(_mm512_and_si512(_mm512_set1_epi32(x),_mm512_set1_epi32(0x7fffff)),_mm512_loadu_si512(tg))!=0; }
static inline void put(u8*b,u64 w){ _mm512_storeu_si512(b,_mm512_maskz_set1_epi8(w,1)); }
#else
static void mkidx(){}
static inline u32 fl2(size_t i,u32 X){ const u8*p=L2+32*i; u32 f=0; for(int k=0;k<8;k++) f|=(u32)gb(p,(1u<<k)-1+(X&((1u<<k)-1)))<<k; return f; }
static inline u32 fl3(size_t i,u32 X){ const u8*p=L3+64*i; u32 f=0; for(int k=0;k<9;k++) f|=(u32)gb(p,(1u<<k)-1+(X&((1u<<k)-1)))<<k; return f; }
static inline bool hit(u32 x){ x&=0x7fffff; bool h=false; for(int k=0;k<16;k++) h|=x==tg[k]; return h; }
static inline void put(u8*b,u64 w){ for(int k=0;k<64;k++) b[k]=w>>k&1; }
#endif
static u64 step(int a,u64 x){ u32 u=x&0x1ffff,y=x>>17&255,z=x>>25; u32 i2=a|(u&0xffff)<<1; u32 i3=u|(y&127)<<17|(u32)a<<24;
  u32 g=fl3(i3,(y>>7)|(z&127)<<1), f=fl2(i2,(u>>16)|(y&63)<<1); return (u64)(u^(1|(u32)f16[i2]<<1))|(u64)(y^f)<<17|(u64)(z^g)<<25; }
struct Jump { u64 M,c,pos; u32 pb,pm; };                              // base cut c with P^24(c) = pos <= M < P^24(c+1)
struct Stream { u64 c; u32 pb,pm; const Tile*mid=0; int mi=0; u8 buf[4096+1024]; int n=0;
  inline void tile(){ if(!mid||mi==mid->len){ if(c>=Cb){fprintf(stderr,"base too short\n");exit(1);} mid=&tiles[base[c++]+2*pb]; pb=mid->nx; mi=0; }
    const Tile&t=tiles[(mid->w[mi>>6]>>(mi&63)&1)+2*pm]; mi++; pm=t.nx;
    for(int j=0;j*64<t.len;j++) put(buf+n+64*j,t.w[j]);
    n+=t.len; }
  void init(const Jump&J){ c=J.c; pb=J.pb; pm=J.pm; mid=0; n=0; u64 p=J.pos; while(1){ tile(); if(p+n>J.M){ int k=J.M-p; memmove(buf,buf+k,n-k); n-=k; break; } p+=n; n=0; } }
  inline void fill(){ while(n<4096) tile(); }
  inline void drop(int k){ memmove(buf,buf+k,n-k); n-=k; } };
static void setup(u64 maxM, vector<Jump>&J){
  double t0=omp_get_wtime(); vector<u32> F=flips(23); NS=&F; NSn=23;
  { vector<Tile> t(2); for(int a=0;a<2;a++){ memset(&t[a],0,sizeof(Tile)); t[a].w[0]=a; t[a].len=1; }
    for(int d=1;d<=12;d++){ vector<Tile> q((size_t)2<<d); for(u32 x=0;x<(1u<<d);x++){ u32 v=x&1,s=x>>1; Tile A=t[v+2*s]; q[2*x]=A; q[2*x].nx=(1-v)|A.nx<<1;
        Tile B=t[v+2*A.nx],C=A; if(A.len+B.len>512){puts("tile");exit(1);} for(int i=0;i<B.len;i++) if(B.w[i>>6]>>(i&63)&1) C.w[(A.len+i)>>6]|=1ull<<((A.len+i)&63);
        C.len=A.len+B.len; C.nx=(1-v)|B.nx<<1; q[2*x+1]=C; } t.swap(q); } tiles=t; }
  Cb=maxM/16834*1.02+2000; base.resize(Cb+4); base[0]=0; base[1]=base[2]=1;                  // letters-1, direct generation
  { u64 len=3; for(u64 r=2;len<Cb;r++){ int l=1+base[r]; while(l-- && len<Cb) base[len++]=r&1; } }
  { vector<u32> S(2,1); for(int d=1;d<=24;d++){ vector<u32> Q((size_t)2<<d); u32 mk=(1u<<(d-1))-1;
      for(size_t x=0;x<(1u<<d);x++){ u32 v=x&1,s=x>>1; u32 f=F[v+2*(size_t)s]; Q[2*x]=S[v+2*(size_t)s]; Q[2*x+1]=S[v+2*(size_t)s]+S[v+2*(size_t)((s^f)&mk)]; } S.swap(Q); }
    u64 pos=0; u32 x=0; size_t k=0; for(u64 c=0;k<J.size();c++){ if(c>=Cb){puts("jump");exit(1);} size_t i=base[c]+2*(size_t)x; u64 nx=pos+S[i];
      while(k<J.size()&&J[k].M<nx){ J[k].c=c; J[k].pos=pos; J[k].pb=x&4095; J[k].pm=x>>12; k++; } pos=nx; x^=F[base[c]+2*(size_t)(x&0x7fffff)]; } }
  fprintf(stderr,"jumps %.0fs\n",omp_get_wtime()-t0);
  f16.resize(1<<17); for(u32 i=0;i<(1u<<17);i++){ u32 a=i&1,x=i>>1; f16[i]=(F[a+2*(size_t)x]&0x1ffff)>>1; }
  L2=lines(16,8,32,false); L3=lines(24,9,64,true); mkidx();
  for(int k=0;k<16;k++){ tg34[k]=0; if(k) for(int i=0;i<LV;i++) tg34[k]|=(u64)(V53[k-1+i]-'0')<<i; tg[k]=tg34[k]&0x7fffff; }
  mt19937_64 r(77); for(int i=0;i<3000;i++){ u64 x=r()&((1ull<<LV)-1); if(i<600) x&=(1ull<<(i%35))-1; int a=r()&1; if(step(a,x)!=slow(a+1,x,LV)){fprintf(stderr,"TABLE %d\n",i);exit(1);} }
  fprintf(stderr,"tables ok %.0fs\n",omp_get_wtime()-t0); NS=0; }
struct Walk { u32 u,y,z; u64 M,sum; Stream s; u32 i2[4096],i3[4096],lo[4096]; int ne;
  void set(u64 x){u=x&0x1ffff;y=x>>17&255;z=x>>25;} u64 st()const{return u|(u64)y<<17|(u64)z<<25;} };
// G walks side by side (the three chains of one walk are latency bound; the walks are independent).  E(g, M, state, letter sum, letters)
#define EACH _Pragma("GCC unroll 8") for(int g=0;g<G;g++)
template<int G,class E> static void run(Walk**w,int n,E emit){
  const u8*l[G]; u32 u[G],y[G],z[G]; EACH { w[g]->s.fill(); l[g]=w[g]->s.buf; u[g]=w[g]->u; y[g]=w[g]->y; z[g]=w[g]->z; w[g]->ne=0; }
  for(int i=0;i<n;i++) EACH { u32 a=l[g][i], q=a|(u[g]&0xffff)<<1; w[g]->i2[i]=q; w[g]->i3[i]=u[g]|a<<24; u[g]^=1|(u32)f16[q]<<1; w[g]->lo[i]=u[g]; }
  for(int i=0;i<n;i++) EACH { Walk&W=*w[g]; if(i+8<n) __builtin_prefetch((L2+32*(size_t)W.i2[i+8]));
      u32 h=fl2(W.i2[i],(W.i3[i]>>16&1)|(y[g]&63)<<1); W.i3[i]|=(y[g]&127)<<17|(y[g]>>7)<<25; y[g]^=h; u32 x=W.lo[i]|y[g]<<17;
      if(__builtin_expect(hit(x),0)) W.lo[W.ne++]=i; }   // event positions; the slot is free, since ne <= i
  int e[G]; EACH e[g]=0;
  for(int i=0;i<n;i++) EACH { Walk&W=*w[g]; if(i+12<n) __builtin_prefetch((L3+64*(size_t)(W.i3[i+12]&0x1ffffff)));
      z[g]^=fl3(W.i3[i]&0x1ffffff,(W.i3[i]>>25)|(z[g]&127)<<1);
      if(__builtin_expect(e[g]<W.ne&&W.lo[e[g]]==(u32)i,0)){ e[g]++; u64 low; if(i+1<n) low=(W.i3[i+1]&0xffffff)|(u64)(W.i3[i+1]>>25)<<24; else low=u[g]|(u64)y[g]<<17;
        u64 sm=W.sum; for(int q=0;q<=i;q++) sm+=1+l[g][q]; emit(g,W.M+i+1,low|(u64)z[g]<<25,sm,l[g]+i); } }
  EACH { Walk&W=*w[g]; u64 t=0; for(int i=0;i<n;i++) t+=l[g][i]; W.sum+=t+n; W.M+=n; W.u=u[g]; W.y=y[g]; W.z=z[g]; W.s.drop(n); } }
static mutex mu;
int main(int c,char**w){
  if(c<3){ puts("usage: scan34 pieces.txt outdir [threads]  |  scan34 test N"); return 1; }
  if(c>2&&!strcmp(w[1],"test")){ u64 N=strtoull(w[2],0,10); vector<Jump> J; mt19937_64 r(5); J.push_back({0}); for(int i=0;i<40;i++) J.push_back({r()%(N-20000)}); sort(J.begin(),J.end(),[](const Jump&a,const Jump&b){return a.M<b.M;});
    vector<Jump> J2=J; setup(max<u64>(N,40000000),J2);
    struct Bits{ vector<u64> W,C; int operator[](u64 m)const{return W[(m-1)>>6]>>((m-1)&63)&1;} } K; K.W.assign(N/64+2,0);          // direct generation, one bit a letter
    { u64 len=0; for(u64 q=1;len<N;q++){ int l=q==1?1:q==2?2:1+K[q]; while(l--&&len<N){ if(!(q&1)) K.W[len>>6]|=1ull<<(len&63); len++; } } }
    K.C.assign(K.W.size()+1,0); for(size_t i=0;i<K.W.size();i++) K.C[i+1]=K.C[i]+__builtin_popcountll(K.W[i]);
    struct PS{ const Bits&K; u64 operator[](u64 m)const{ u64 q=m>>6,r=m&63; return m+K.C[q]+(r?__builtin_popcountll(K.W[q]&((1ull<<r)-1)):0);} } P{K};
    int bad=0; for(auto&j:J2){ static Stream s; s.init(j); s.fill(); for(int i=0;i<4096;i++) bad+= s.buf[i]!=K[j.M+1+i]; } printf("jumps: %zu, bad letters %d\n",J2.size(),bad);
    static Walk W[4]; Walk*w[4]; const u64 H=(N-9000)/4096/4*4096; u64 cmp=0,b2=0,b3=0,ne=0,be=0; vector<Jump> Q; for(int g=0;g<4;g++) Q.push_back({g*H});
    { u64 pos=0; u32 x=0; int k=0; for(u64 c=0;k<4;c++){ u64 nx=pos; u32 mp=x>>12; const Tile&t=tiles[base[c]+2*(x&4095)]; for(int i=0;i<t.len;i++){ const Tile&q=tiles[(t.w[i>>6]>>(i&63)&1)+2*mp]; nx+=q.len; mp=q.nx; }
        while(k<4&&Q[k].M<nx){ Q[k].c=c; Q[k].pos=pos; Q[k].pb=x&4095; Q[k].pm=x>>12; k++; } pos=nx; x=step(base[c],x)&0xffffff; } }
    auto col=[&](u64 M,u64 x){ u64 m=M; for(int j=0;j<LV;j++){ cmp++; b2+=(m&1)!=(x>>j&1); if(m>N) break; m=P[m]; } };
    // first one walk alone (it gives the start states), then all four together; both are compared with direct P
    u64 S[5]; for(int g=0;g<4;g++){ w[g]=&W[g]; W[g].M=Q[g].M; W[g].sum=P[Q[g].M]; W[g].s.init(Q[g]); } S[0]=0; W[0].set(0);
    auto ev=[&](int,u64 M,u64 x,u64 sm,const u8*){ ne++; be+= sm!=P[M]; col(M,x); };
    for(int g=0;g<4;g++) while(W[0].M<(g+1)*H){ run<1>(w,4096,ev); col(W[0].M,W[0].st()); be+=W[0].sum!=P[W[0].M]; if(W[0].M==(g+1)*H) S[g+1]=W[0].st(); }
    u64 ne1=ne; ne=0; W[0].M=W[0].sum=0; W[0].s.init(Q[0]); for(int g=0;g<4;g++) W[g].set(S[g]);
    while(W[0].M<H){ for(int g=0;g<4;g++){ W[g].s.fill(); for(int i=0;i<4096;i++) b3+=W[g].s.buf[i]!=K[W[g].M+1+i]; } run<4>(w,4096,ev); for(int g=0;g<4;g++){ col(W[g].M,W[g].st()); be+=W[g].sum!=P[W[g].M]; } }
    for(int g=0;g<4;g++) be+=W[g].st()!=S[g+1];
    be+=ne!=ne1;
    // small cuts, all levels in range, one letter at a time
    u64 x=0; for(u64 M=1;M<=2000000&&M<=N;M++){ x=step(K[M],x); u64 m=M; for(int j=0;j<LV;j++){ cmp++; b2+=(m&1)!=(x>>j&1); if(m>N) break; m=P[m]; } }
    printf("walk to %llu: letters differ %llu; column bits compared with direct P: %llu, differ %llu; events %llu, bad %llu\n",(unsigned long long)(4*H),(unsigned long long)b3,(unsigned long long)cmp,(unsigned long long)b2,(unsigned long long)ne,(unsigned long long)be); return bad||b2||b3||be; }
  struct Pc { u64 a,x,b,y,sum; int id; bool done; }; vector<Pc> p; string dir=w[2]; int nt=c>3?atoi(w[3]):2;
  { FILE*f=fopen(w[1],"r"); if(!f){perror(w[1]);return 1;} Pc q; unsigned long long a,x,b,y; while(fscanf(f,"%llu %llx %llu %llx",&a,&x,&b,&y)==4){ q={a,x,b,y,0,(int)p.size(),false}; p.push_back(q);} fclose(f); }
  if(p.empty()){fprintf(stderr,"no pieces\n");return 1;}
  u64 mx=0; vector<Jump> J; for(auto&q:p){ mx=max(mx,q.b); string s=dir+"/piece"+to_string(q.id)+".ck"; if(FILE*f=fopen(s.c_str(),"r")){ unsigned long long M,x,S; int d; if(fscanf(f,"%llu %llx %llu %d",&M,&x,&S,&d)==4){ q.a=M;q.x=x;q.sum=S;q.done=d; } fclose(f);} J.push_back({q.a}); }
  setup(mx,J);
  atomic<int> next(0); double t0=omp_get_wtime(); vector<thread> th;
  for(int t=0;t<nt;t++) th.emplace_back([&]{ const int G=4; Walk*all=new Walk[G]; Walk*W[G]; int id[G]; FILE*f[G]; u64 nck[G]; vector<string> pend[G]; int na=0; for(int g=0;g<G;g++) W[g]=all+g;
      auto ck=[&](int g,int d){ string s=dir+"/piece"+to_string(id[g]); for(auto&z:pend[g]) fputs(z.c_str(),f[g]); fflush(f[g]); pend[g].clear(); FILE*h=fopen((s+".tmp").c_str(),"w");
        fprintf(h,"%llu %llx %llu %d\n",(unsigned long long)W[g]->M,(unsigned long long)W[g]->st(),(unsigned long long)W[g]->sum,d); fclose(h); rename((s+".tmp").c_str(),(s+".ck").c_str()); nck[g]=W[g]->M+(1ull<<33); };
      auto emit=[&](int g,u64 M,u64 x,u64 sm,const u8*l){ char z[200]; for(int h=0;h<16;h++) if(!((x^tg34[h])&0x7fffff)){ u64 d=x^tg34[h]; int k2=d?__builtin_ctzll(d):LV;
          snprintf(z,200,"%d %llu %d %llu %d\n",h-1,(unsigned long long)M,k2,(unsigned long long)sm,1+l[0]); pend[g].push_back(z);} };
      while(1){
        while(na<G){ int k=next++; if(k>=(int)p.size()) break; Pc&q=p[k]; if(q.done) continue; id[na]=k; f[na]=fopen((dir+"/piece"+to_string(k)+".log").c_str(),"a"); W[na]->set(q.x); W[na]->M=q.a; W[na]->sum=q.sum; W[na]->s.init(J[k]); nck[na]=q.a+(1ull<<33); pend[na].clear(); na++; }
        if(!na) break;
        u64 n=4096; for(int g=0;g<na;g++) n=min(n,p[id[g]].b-W[g]->M);
        if(na==4) run<4>(W,n,emit); else if(na==3) run<3>(W,n,emit); else if(na==2) run<2>(W,n,emit); else run<1>(W,n,emit);
        for(int g=0;g<na;g++){ if(W[g]->M>=nck[g]) ck(g,0);
          if(W[g]->M==p[id[g]].b){ Pc&q=p[id[g]]; ck(g,1); fclose(f[g]); { lock_guard<mutex> l(mu); printf("piece %d ends at %llu: state %llx, expected %llx: %s  lettersum %llu  t=%.0fs\n",id[g],(unsigned long long)q.b,(unsigned long long)W[g]->st(),(unsigned long long)q.y,W[g]->st()==q.y?"OK":"MISMATCH",(unsigned long long)W[g]->sum,omp_get_wtime()-t0); fflush(stdout); }
            na--; swap(W[g],W[na]); id[g]=id[na]; f[g]=f[na]; nck[g]=nck[na]; swap(pend[g],pend[na]); g--; } } } });
  for(auto&x:th) x.join(); }
