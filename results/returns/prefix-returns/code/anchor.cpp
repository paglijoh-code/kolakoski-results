#include <cstdio>
#include <cassert>
#include <array>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
using namespace std;
using U=uint32_t;
using L=uint64_t;
int main(int argc,char**argv){
 const int d=atoi(argv[1]);const L N=strtoull(argv[2],0,10);
 assert(d>=5&&d<=28&&N>=100&&N<40000000000ULL);
 vector<array<U,2>> g(1);
 for(int k=1;k<=d;k++){
  vector<array<U,2>> h(1u<<k);
  for(U i=0;i<g.size();i++){
   auto [a,b]=g[i];h[2*i]={2*a+1,2*g[a][0]+1};h[2*i+1]={2*b,2*g[b][1]};
  }
  g.swap(h);
 }
 vector<L> w(N/64+4);w[0]=6;
 auto read=[&](L j)->U{return (w[j/64]>>(j%64))&1;};
 for(L i=2,k=3;k<N+5;i++){
  int a=1+read(i);
  if(i&1){
   L r=(1<<a)-1;
   w[k/64]|=r<<(k%64);
   if((k%64)==63)w[k/64+1]|=r>>1;
  }
  k+=a;
 }
 L idx=2;
 for(int h=0;idx<N;h++){
  printf("P^%d(2)=%lu\n",h,idx);
  L p=idx;
  for(L b=0;b<idx/64;b++)p+=__builtin_popcountll(w[b]);
  p+=__builtin_popcountll(w[idx/64]&((1ULL<<(idx%64))-1));
  idx=p;
 }
 U c=0,all=(1u<<d)-1;
 L first[32]={},f0=0,fs=0,fstar=0,fc=0;
 U best=0;
 for(L i=0;i<N;i++){
  U a=read(i);
  if(i>0&&c==0){
   if(!f0)f0=i;
   if(!a&&read(i+1)&&read(i+2)){
     if(!fs)fs=i;
     fc++;
     if(fc<=32)printf("seed=%lu\n",i);
   }
  }
  if(i>1&&a&&c==all&&!fstar)fstar=i;
  if(i&&!a&&!(c&((1u<<best)-1))&&read(i+1)&&read(i+2)){
    U r=__builtin_ctz(c|(1u<<d));
    while(r>best){++best;first[best]=i;}
  }
  c=g[c][a];
 }
 for(int h=1;h<=d;h++)printf("seed depth %d first=%lu\n",h,first[h]);
 printf("N=%lu d=%d first0=%lu firststar=%lu firstseed=%lu number=%lu\n",N,d,f0,fstar,fs,fc);
}
