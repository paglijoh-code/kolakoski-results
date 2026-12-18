// g++ -O3 -fopenmp -std=c++17 return_bound.cpp -o return_bound
// OMP_NUM_THREADS=4 ./return_bound
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using I=int64_t;
struct Arc { int dest,cost,peak; };
struct Row { Arc e[2]; };
constexpr int d=23,cap=768;
// cost per output letter is 2499 for 1 and -2501 for 2.
vector<Row> build(){
 vector<Row> g(1);
 g[0].e[0]={0,2499,2499}; g[0].e[1]={0,-2501,0};
 for(int j=1;j<=d;j++){
    vector<Row> f(1<<j);
    for(int s=0;s<(1<<j);s++){
        int b=s&1;
        Arc x=g[s/2].e[b],y=g[x.dest].e[b];
        f[s].e[0]={2*x.dest+1-b,x.cost,x.peak};
        f[s].e[1]={2*y.dest+1-b,x.cost+y.cost,max(x.peak,x.cost+y.peak)};
    }
    g.swap(f);
 }
 return g;
}
// A register at each derivative. Encode last letter (+1), double and
// whether a previous run occurred in this row, in four bits.
struct Registers {
 uint64_t v[2]={};
 bool append(int a){
   for(unsigned j=0;j<32;j++){
     uint64_t &word=v[j/16]; int sh=(j%16)*4;
     int r=(word>>sh)&15;
     if((r&3)==a){
       if(r&4)return false;
       word|=4ULL<<sh;
       a=2;
     }else{
       word=(word&~(15ULL<<sh))|(uint64_t(a+(r?8:0))<<sh);
       if(!(r&8)||(r&4))return true;
       a=1;
     }
   }
   std::abort();
 }
};
struct Node { Registers stack; int phase; I cost; };
int main(){
 auto g=build();
 I visited=0,terminal=0,maxcost=0,peak=0;
 int longest=0;
 for(auto &r:g) peak=max<I>(peak,r.e[1].peak);
 #pragma omp parallel for schedule(dynamic) reduction(+:visited,terminal) reduction(max:longest,maxcost)
 for(int l=0;l<(1<<d);l+=4096){
    vector<Node> v,w;
    for(int i=l;i<l+4096;i++)v.push_back({{},i,0});
    for(int h=1;h<=cap&&!v.empty();h++){
      w.clear();
      for(size_t i=0;i<v.size();i++){
        if(i+24<v.size())__builtin_prefetch(&g[v[i+24].phase]);
        const auto &p=v[i];auto &r=g[p.phase];
        for(int a=1;a<=2;a++){
           Arc e=r.e[a-1];I c=p.cost+e.cost;
           if(c<=0)continue;
           auto st=p.stack;
           if(!st.append(a))continue;
           w.push_back({st,e.dest,c});
           maxcost=max(maxcost,c);
        }
      }
      if(!w.empty())longest=max(longest,h);
      visited+=w.size();
      if(h==cap)terminal+=w.size();
      v.swap(w);
    }
 }
 printf("roots=%d nodes=%lld longest=%d live_at_cap=%lld\n",1<<d,(long long)visited,longest,(long long)terminal);
 printf("full_tile_bound=%lld partial_tile_bound=%lld total=%lld\n",(long long)maxcost,(long long)peak,(long long)(maxcost+peak));
 assert(terminal==0&&maxcost+peak<=5000000);
}
