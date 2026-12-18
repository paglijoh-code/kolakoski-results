// C++17. Exact, powers of 3 denominators. Small suffix transducer plus depth-first stack.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
using namespace std;
using I=__uint128_t; using U=uint32_t; using B=uint64_t;
struct Cell{B u,l;U dest,len;};
struct Node{I u,l;B len;};
vector<array<Cell,2>> tab(1);
I p[77];
int d,phase[77];U state;
Node dfs(int h,int a){
 if(h==d){
  auto x=tab[state][a]; state=x.dest;
  return {x.u,x.l,x.len};
 }
 int v=phase[h];phase[h]^=1;
 Node x=dfs(h-1,v);
 if(!a)return {2*x.u,2*x.l,x.len};
 Node y=dfs(h-1,v);
 return {min(p[h],2*(x.u+y.u)),max(p[h],2*(x.l+y.l)),x.len+y.len};
}
void show(I x){char s[45];int j=45;do{s[--j]='0'+x%10;x/=10;}while(x);printf(" %.*s",45-j,s+j);}
int main(int argc,char**argv){
 int H=atoi(argv[1]),D=atoi(argv[2]); assert(H<=71&&D>=0&&D<=19);
 p[0]=1; tab[0][0]={1,0,0,1};tab[0][1]={1,1,0,1};
 puts("h length u_num l_num u l ratio");
 Node last{};
 for(int h=1;h<=H;h++){
   p[h]=3*p[h-1];d=min(h,D);
   if(h<=D){
     vector<array<Cell,2>> t(tab.size()*2);
     for(U z=0;z<t.size();z++){
       U v=z&1;
       auto x=tab[z>>1][v],y=tab[x.dest][v];
       t[z][0]={2*x.u,2*x.l,2*x.dest+1-v,x.len};
       t[z][1]={min((B)p[h],2*(x.u+y.u)),max((B)p[h],2*(x.l+y.l)),2*y.dest+1-v,x.len+y.len};
     }
     tab.swap(t);
   }
   Node x;
   if(h<=D||h==1){
     state=tab.size()-1;fill(phase,phase+h+1,1);
     x=dfs(h,1);
   }else{
     // The first child is the previous root, including its terminal counters.
     phase[h]=0;
     auto y=dfs(h-1,1);
     x={min(p[h],2*(last.u+y.u)),max(p[h],2*(last.l+y.l)),last.len+y.len};
   }
   last=x;
   printf("%d %lu",h,x.len);show(x.u);show(x.l);
   printf(" %.10Lf %.10Lf %.10Lf\n",(long double)x.u/p[h],(long double)x.l/p[h],(long double)x.l/x.u);
   fflush(stdout);
 }
}
