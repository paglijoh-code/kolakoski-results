#include <immintrin.h>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <ctime>
#include <cstdlib>
using namespace std;
using U=uint32_t;
using Vec=__m512i;
struct Level {
  U count;
  array<vector<U>,2> dest;
  array<vector<Vec>,2> perm;
  vector<Vec> bad;
  Level(U n):count(n),bad(n){
    for (int c=0;c<2;c++) { dest[c].resize(n); perm[c].resize(n); }
  }
};
U cross(int a,U s,int width) {
  if(!width)return 0;
  U bit=1u<<(width-1);
  int b=1+!!(s&bit);
  U t=s&(bit-1);
  for(int i=0;i<a;i++)t=cross(b,t,width-1);
  return ((s&bit)^bit)|t;
}
Vec compose(Vec p,Vec q){return _mm512_permutexvar_epi8(p,q);} // q(p(x))
uint64_t sizeOf(Vec v){ return __builtin_popcountll(_mm512_test_epi8_mask(v,v)); }
void report(const Level& l,int width) {
  uint64_t n=0;
  for (Vec v:l.bad)n+=sizeOf(v);
  printf("width %d avoiding %lu time %.3f\n",width,n,double(clock())/CLOCKS_PER_SEC);
  fflush(stdout);
}
Level table(int width,U target,int q){
  Level l(1);
  for(int b=0;b<2;b++){
    unsigned char p[64];
    for(U i=0;i<64;i++) p[i]=cross(1+b,i,6);
    l.perm[b][0]=_mm512_loadu_si512(p);
  }
  for (int i=7;i<=width;i++) {
    Level next(l.count*2);
    for(U b=0;b<2;b++) for(U h=0;h<l.count;h++){
      U x=b*l.count+h;
      U mid=l.dest[b][h];
      Vec p=l.perm[b][h];
      next.dest[0][x]=(1-b)*l.count+mid;
      next.perm[0][x]=p;
      next.dest[1][x]=(1-b)*l.count+l.dest[b][mid];
      next.perm[1][x]=compose(p,l.perm[b][mid]);
      if (i>q) {
        Vec both=l.bad[h]&compose(p,l.bad[mid]);
        U k=i-q;
        U lo=x*64u;
        if((lo>>k)==target && k>=6) both=_mm512_setzero_si512();
        if(k<6 && ((target<<k)>>6)==x) {
           uint64_t bits=((1ull<<(1u<<k))-1)<<((target<<k)%64);
           both=_mm512_maskz_mov_epi8(~bits,both);
        }
        next.bad[x]=both;
      }
      if (i==q) {
        next.bad[x]=_mm512_set1_epi8(-1);
        if(x==target/64)next.bad[x]=_mm512_maskz_mov_epi8(~(1ull<<(target%64)),next.bad[x]);
      }
    }
    l=move(next);
    if(i>=q)report(l,i);
  }
  return l;
}
vector<int> pad(int b,int steps){
  vector<int> w;
  for(int j=0;j<steps;j++){
    vector<int> v;
    int c=b;
    for(int a:w){v.insert(v.end(),a,c+1); c^=1;}
    v.push_back(c+1);
    w.swap(v);
  }
  return w;
}

vector<int> expand(const vector<int>& w, int b) {
  vector<int> v;
  for (int a:w) {v.insert(v.end(),a,b+1); b^=1;}
  v.push_back(b+1);
  return v;
}
int main(int argc,char **argv){
  assert(argc==6);
  int width=atoi(argv[1]); U target=atoi(argv[2]);int q=atoi(argv[3]),steps=atoi(argv[4]),extra=atoi(argv[5]);
  assert(width>=q && width<=29 && target<(1u<<q)&&q>=7 && extra>=0 && extra+width<=32);
  printf("width %d target %u depth %d pad %d extra %d\n",width,target,q,steps,extra);
  Level l=table(width,target,q);
  vector<int> w=pad(0,steps), r=pad(1,steps);
  vector<int> full(w.rbegin(),w.rend()); full.insert(full.end(),r.begin(),r.end());
  uint64_t work=0;
  unsigned char id[64];for(int i=0;i<64;i++)id[i]=i;
  vector<U> misses;
  for(U h=0;h<l.count;h++){
    Vec remaining=l.bad[h],p=_mm512_loadu_si512(id);
    U x=h;
    for(int a:full){
      if(!_mm512_test_epi8_mask(remaining,remaining))break;
      int b=a-1;
      p=compose(p,l.perm[b][x]);
      x=l.dest[b][x];
      remaining&=compose(p,l.bad[x]);
      work++;
    }
    uint64_t m=_mm512_test_epi8_mask(remaining,remaining);
    for(;m;m&=m-1) misses.push_back(h*64+__builtin_ctzll(m));
  }
  printf("traversed %lu transitions, all %zu missing %zu time %.3f\n",work,full.size(),misses.size(),double(clock())/CLOCKS_PER_SEC);fflush(stdout);
  vector<vector<int>> waves(1,full);
  for(int e=0;e<extra && !misses.empty();e++){
    vector<vector<int>> next;
    for(auto& w:waves)for(int b=0;b<2;b++)next.push_back(expand(w,b));
    waves.swap(next);
    vector<U> survivors;
    // Each mark records the first e+width bits at the original left end.
    for(U old:misses)for(U bit=0;bit<2;bit++){
      U m=2*old+bit;
      U y=m&((1u<<width)-1);
      auto bad=[&](){ Vec v=l.bad[y/64];return (_mm512_test_epi8_mask(v,v)>>(y%64))&1;};
      if(!bad())continue;
      for(int a:waves[m>>width]){
        U x=y/64;
        Vec p=l.perm[a-1][x];
        y=l.dest[a-1][x]*64+reinterpret_cast<unsigned char*>(&p)[y%64];
        if(!bad())break;
      }
      if(bad())survivors.push_back(m);
    }
    misses.swap(survivors);
    printf("extra %d remaining %zu time %.3f\n",e+1,misses.size(),double(clock())/CLOCKS_PER_SEC);fflush(stdout);
  }
  return !misses.empty();
}
