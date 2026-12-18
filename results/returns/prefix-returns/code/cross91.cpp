// Independent meet in the middle. K is stored as 1-bit, start from
// C_6(i) via six literal applications of P to the surviving cuts, then
// C_20(P^6(i)) by reading 2 letters at once. No 26-bit lookup table.
#include <vector>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <cassert>
using namespace std;
using L=uint64_t; using U=uint32_t;
const L N=700000000, cap=8100000000ULL;
struct Witness{U i;L q;};
int main(){
 vector<uint8_t> w(cap/8+8);
 auto b=[&](L i){return (w[i/8]>>(i%8))&1;};
 L k=0;
 auto put=[&](int c){if(c)w[k/8]|=1u<<(k%8);k++;};
 put(0);put(1);put(1);
 for(L i=2;k<cap;i++){
    put(i%2);
    if(b(i))put(i%2);
 }
 vector<Witness> cand;
 // Stagger six prefix readers. Each reader only moves forward.
 L at[6]={},end[6]={};
 for(U i=1;i<N;i++){
    int a=i%2;
    if(a && (i==1||!b(i)))continue;
    L q=i;
    for(int j=0;j<6;j++){
        assert(q<cap);
        while(at[j]<q)end[j]+=1+b(at[j]++);
        q=end[j];
        if(j<5&&(q%2)!=a)break;
        if(j==5){assert(q<cap);cand.push_back({i,q});}
    }
 }
 printf("surviving six bits %zu last %lu\n",cand.size(),cand.back().q);fflush(stdout);
 // build full transition as two layers at once by direct recurrence
 const int d=20;
 vector<U> f[2];for(auto& v:f)v.resize(1);
 for(int j=1;j<=d;j++){
    vector<U>a[2];for(auto&v:a)v.resize(1<<j);
    for(U x=0;x<(1u<<j);x++){
        U z=x/2;
        for(int t=0;t<2;t++){z=f[x%2][z];a[t][x]=2*z+1-x%2;}
    }
    for(int t=0;t<2;t++)a[t].swap(f[t]);
 }
 // Use low 19 bits instead of 20 for pair table and compose high xor.
 vector<U> jump(1<<21);
 const U half=1u<<19;
 for(U c=0;c<half;c++)for(U r=0;r<4;r++){
     U y=f[r/2][f[r%2][c]];
     assert((half^y)==f[r/2][f[r%2][c+half]]);
     jump[4*c+r]=y;
 }
 L cur=0;
 U ph=0,zero=0,star=0,seed=0,nseed=0;
 for(auto e:cand){
   while(cur+1<e.q){
      U r=(w[cur/8]>>(cur%8))&3;
      ph=(ph&half)^jump[4*(ph&(half-1))+r];cur+=2;
   }
   U u=e.q==cur?ph:f[b(cur)][ph];
   if(u==0&&e.i%2==0){
     if(!zero)zero=e.i;
     if(!b(e.i)&&b(e.i+1)&&b(e.i+2)){nseed++;if(!seed)seed=e.i;}
   }
   if(u==2*half-1&&e.i%2&&!star)star=e.i;
 }
 printf("N=%lu d=26 first0=%u firststar=%u firstseed=%u number=%u\n",N,zero,star,seed,nseed);
 assert(zero==262641228&&star==675612269&&seed==0);
}
