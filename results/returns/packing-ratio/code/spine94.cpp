// literal K: recompute exact adaptive cut bounds at one cut
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
using I=__int128_t;
vector<unsigned char> K={0,1,2,2};
U run=3;
void need(U n){
 while(K.size()<=n){
  U a=K[run];
  for(U i=0;i<a;i++)K.push_back(1+(run%2==0));
  ++run;
 }
}
struct Cost{I u,l;};
void show(I x){char s[52];int i=52;do{s[--i]='0'+x%10;x/=10;}while(x);printf(" %.*s",52-i,s+i);}
int main(int argc,char**argv){
 int H=atoi(argv[1]);assert(H>=1&&H<=46);
 vector<U> N={1}; // cuts 1,...,N
 for(int h=1;h<=H;h++){
  need(N.back()+1);U v=0;
  for(U j=1;j<=N.back();j++)v+=K[j+1];
  N.push_back(v);
 }
 need(N.back()+1);
 puts("h length u_num l_num u l ratio");
 for(int h=1;h<=H;h++){
  vector<Cost> a(N[h-1]);
  I p=3;
  for(U j=0,i=0;j<N[h-1];j++){
   U r=K[j+2],t=0;
   for(U m=0;m<r;m++)t+=K[2+i++]-1;
   a[j]={min(3u,2*r),max(3*(r-1),2*t)};
   if(j+1==N[h-1]) assert(i==N[h]);
  }
  for(int k=h-2;k>=0;k--){
   p*=3;
   for(U j=0,i=0;j<N[k];j++){
    U r=K[j+2];Cost b=a[i++];
    if(r==2){b.u+=a[i].u;b.l+=a[i++].l;}
    a[j]={min(p,2*b.u),max(p*(r-1),2*b.l)};
    if(j+1==N[k]) assert(i==N[k+1]);
   }
  }
  auto v=a[0];
  printf("%d %u",h,N[h]);show(v.u);show(v.l);
  printf(" %.10Lf %.10Lf %.10Lf\n",(long double)v.u/p,(long double)v.l/p,(long double)v.l/v.u);fflush(stdout);
 }
}
