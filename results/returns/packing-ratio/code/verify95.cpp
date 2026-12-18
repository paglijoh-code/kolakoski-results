// MSB-first with precomputed sibling graph and interval arithmetic, synchronous.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <array>
#include <vector>
#include <cstdlib>
using namespace std;
using I=int64_t; using U=uint32_t;
struct State { I lo,hi,diff; };
I ceil23(I x){return (2*x + (x>=0?2:0))/3;}
int main(int argc,char **argv){
 int mode=atoi(argv[1]),k=atoi(argv[2]),cap=atoi(argv[3]);
 assert(k>0&&k<=21);
 I unit=mode?10000000LL:1000000000000000LL;
 I A=unit/1000*atoi(argv[4]);
 U N=1u<<k;
 vector<array<U,2>> G(1);
 for(U n=1;n<N;n*=2){
  vector<array<U,2>> f(2*n);
  for(U a=0;a<2;a++) for(U x=0;x<n;x++){
   U z=G[x][a];
   f[a*n+x]={(1-a)*n+z,(1-a)*n+G[z][a]};
  }
  G.swap(f);
 }
 vector<U> J(2*N);
 vector<State> x(2*N),y(2*N);
 for(U t=0;t<2*N;t++){
   J[t]=(t/N)*N+G[t%N][t/N];
   x[t]={(t/N)*unit,A,A-(t/N)*unit};
 }
 for(int n=1;n<=cap;n++){
  U count=0;I gap=-A;
  for(U t=0;t<2*N;t++){
    State hull={A+1,0,-A};
    for(U j=2*(t%N);j<2*(t%N)+2;j++){
      State c=x[j];
      if(mode&&c.lo>c.hi)continue;
      if(t>=N){
        State d=x[J[j]];
        if(mode&&d.lo>d.hi)continue;
        c.lo+=d.lo;c.hi+=d.hi;c.diff+=d.diff;
      }
      I l=max(mode==1?x[t].lo:I(t/N)*(mode==2?0:unit),(2*c.lo)/3);
      I u=min(mode==1?x[t].hi:(mode==2?2*A:A),ceil23(c.hi));
      if(mode&&l>u)continue;
      hull.lo=min(hull.lo,l);
      hull.hi=max(hull.hi,u);
      hull.diff=max(hull.diff,min(u-l,ceil23(c.diff)));
    }
    if(mode==2){
      hull.lo=max(hull.lo,x[t].lo);
      hull.hi=min(hull.hi,x[t].hi);
    }
    if(!mode)hull.lo=min(hull.lo,A);
    y[t]=hull;
    if(t>=N){
      count+=mode?hull.lo>hull.hi:hull.diff<0;
      gap=max(gap,hull.diff);
    }
  }
  x.swap(y);
  if(count==N){
    printf("%d %u %ld\n",n,count,mode?0:gap);return 0;
  }
 }
 return 1;
}
