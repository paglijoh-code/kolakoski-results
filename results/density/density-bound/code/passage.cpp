// g++ -std=c++17 -fopenmp -march=native -O3 passage.cpp -o passage
// ./passage 28 15 50 2048 28 [sign]    (sign omitted = both); optional env BLO/BHI select a block range (chunked runs)
// Positive-prefix search on a smooth driver. Uses phase bits from MSB to LSB.
#include <cstdio>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint32_t; using Z=int64_t; using L=uint64_t;
struct Arc{
 L raw;
 Arc():raw(0){}
 Arc(U t,int l,int d){
   if(t>=(1u<<28)||l<0||l>=(1<<22)||d>=8192||d< -8192) abort();
   raw=t+(L(l)<<28)+(L(d)<<50);
 }
 U dest() const {return raw&((1u<<28)-1);}
 int length() const {return int((raw>>28)&((1u<<22)-1));}
 int disc() const {return int(raw>>50)-int((raw>>63)<<14);}
};
static_assert(sizeof(Arc)==8);
struct Pair{Arc a[2];};
Pair *tab;
void build(int h,int r){
 tab=new Pair[1]();
 for(int j=1;j<=h;j++){
  U m=1u<<(j-1);
  Pair *b=new Pair[2*m];
  #pragma omp parallel for schedule(static)
  for(U s=0;s<m;s++)for(U x:{0u,1u}){
   auto u=tab[s].a[x],v=tab[u.dest()].a[x];
   int e=j<=r,d=e*(2*int(x)-1);
   b[x*m+s].a[0]={u.dest()+(1-x)*m,u.length()+e,u.disc()+d};
   b[x*m+s].a[1]={v.dest()+(1-x)*m,u.length()+v.length()+2*e,u.disc()+v.disc()+2*d};
  }
  delete[] tab;tab=b;
 }
}
struct Stack{
 // nibble bits: 0 symbol, 1 double, 2 noninitial, 3 nonempty.
 unsigned char data[16]={};
 bool push(int x){
  for(int i=0;i<32;i++){
   int p=4*(i&1);auto &b=data[i/2];
   int a=(b>>p)&15;
   if(!a){b|=(8+x)<<p;return true;}
   if((a&1)==x){
     if(a&2)return false;
     b|=2<<p;x=1;
   }else{
     b=(b&~(15<<p))|((12+x)<<p);
     if((a&2)||!(a&4))return true;
     x=0;
   }
  }
  abort();
 }
};
struct Task{Z v;U s;Stack stack;};
struct Stat{
 L live=0,unresolved=0;
 Z mx=0;
 int longest=0;
 void combine(const Stat &z){
  live+=z.live;unresolved+=z.unresolved;mx=max(mx,z.mx);longest=max(longest,z.longest);
 }
};
static unsigned long long BLO=0,BHI=~0ull;
Stat run(int h,int bits,int ppm,int sign,int lim){
 const U step=1u<<min(13,bits),roots=1u<<bits;
 Stat res;
 #pragma omp parallel
 {
  Stat st;
  vector<Task> a,b;
  a.reserve(step*4);b.reserve(step*4);
  #pragma omp for schedule(dynamic,1)
  for(U start=0;start<roots;start+=step){
   if(start/step<BLO||start/step>=BHI)continue; // chunked legs (local copy; original untouched)
   a.clear();
   for(U j=start;j<start+step;j++){
    U s=(bits==h)?j:((j*0x9e3779b9u)&((1u<<h)-1));
    a.push_back({0,s,{}});
   }
   for(int depth=1;!a.empty()&&depth<=lim;depth++){
    b.clear();
    for(size_t t=0;t<a.size();t++){
      if(t+24<a.size())__builtin_prefetch(tab+a[t+24].s,0,1);
      const Task &q=a[t]; Pair rec=tab[q.s];
      for(int x:{0,1}){
       Arc e=rec.a[x];
       Z v=q.v+1000000LL*sign*e.disc()-Z(ppm)*e.length();
       if(v<=0) continue;
       Stack z=q.stack;
       if(!z.push(x))continue;
       st.mx=max(st.mx,v);
       b.push_back({v,e.dest(),z});
      }
    }
    st.live+=b.size();
    if(!b.empty())st.longest=max(st.longest,depth);
    if(depth==lim)st.unresolved+=b.size();
    a.swap(b);
   }
  }
  #pragma omp critical
  res.combine(st);
 }
 return res;
}
int main(int argc,char**argv){
 if(argc<6)return 1;
 int h=atoi(argv[1]),r=atoi(argv[2]),ppm=atoi(argv[3]),lim=atoi(argv[4]),bits=atoi(argv[5]),one=argc>6?atoi(argv[6]):0;
 assert(h>=1&&h<=28&&r>=1&&r<=h&&ppm>0&&ppm<1000000&&lim>=1&&lim<=2048&&bits>=1&&bits<=h&&abs(one)<=1);
 if(getenv("BLO"))BLO=strtoull(getenv("BLO"),0,10); if(getenv("BHI"))BHI=strtoull(getenv("BHI"),0,10);
 if(getenv("BLO")||getenv("BHI"))printf("block range [%llu,%llu)\n",BLO,BHI);
 double t=omp_get_wtime(); build(h,r);
 printf("h=%d r=%d ppm=%d limit=%d roots=%u table_seconds=%.3f\n",h,r,ppm,lim,1u<<bits,omp_get_wtime()-t);
 fflush(stdout);
 bool ok=bits==h;
 for(int s:{1,-1})if(!one||one==s){
   t=omp_get_wtime();
   auto u=run(h,bits,ppm,s,lim);
   printf("sign=%d live=%llu longest=%d max_excess=%lld unresolved=%llu seconds=%.3f\n",s,(unsigned long long)u.live,u.longest,(long long)u.mx,(unsigned long long)u.unresolved,omp_get_wtime()-t);
   fflush(stdout);ok=ok&&!u.unresolved;
 }
 puts(bits<h?"SAMPLE":ok?"CERTIFIED":"OPEN");delete[] tab;return ok?0:2;
}

