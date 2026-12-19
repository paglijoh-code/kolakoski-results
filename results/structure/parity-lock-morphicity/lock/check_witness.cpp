// Standalone verifier, no tables or data from the search. The first expansion
// phase is the MOST significant bit of a state. Zero-based cuts, P(0)=0.
// g++ -O3 -std=c++17 check_witness.cpp -o check && ./check
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t; using B=unsigned long long;
struct Row {U next[2],length[2];};
int main(){
  constexpr U depth=38, low=14, high=depth-low;
  B at[2]={809110,876020},col[2]={};
  // Fixed-point iteration is independent of the run-queue word generator.
  vector<unsigned char> w={1,2};
  while(w.size()<300000000){
    vector<unsigned char> s;s.reserve(w.size()*2);
    for(U i=0;i<w.size();i++)s.insert(s.end(),w[i],1+i%2);
    w.swap(s);
  }
  assert(w[at[0]]==w[at[1]]);
  assert(w[at[0]-1]!=w[at[1]-1] && w[at[0]+1]!=w[at[1]+1]);
  vector<unsigned char> left,right={w[at[0]]};
  printf("common seed %u\n",right[0]);
  for(U j=0;j<low;j++){
    B len=0,idx=0;
    for(U u=0;u<2;u++){
      col[u]|=(at[u]%2)<<j;
      assert(at[u]<w.size());while(idx<at[u])len+=w[idx++];
      at[u]=len;
    }
  }
  // For each possible ordered phase word record the next phase word
  // and the physical length contributed by a single input letter.
  vector<Row> t={{{0,0},{1,1}}};
  for(U size=1;size<(1u<<high);size*=2){
    vector<Row> s(2*size);
    for(U bit=0;bit<2;bit++)for(U i=0;i<size;i++){
      U x=i,sum=0;
      for(U r=0;r<2;r++){
        sum+=t[x].length[bit]; x=t[x].next[bit];
        s[i+size*bit].length[r]=sum;s[i+size*bit].next[r]=x+size*(1-bit);
      }
    }
    t.swap(s);
  }
  U z=0;B stop=0,y=0;
  for(U u=0;u<2;u++){
    assert(at[u]<w.size());
    while(stop<at[u]){
      U l=w[stop++]-1;
      y+=t[z].length[l];z=t[z].next[l];
    }
    for(U j=0;j<high;j++)col[u]|=B((z>>(high-1-j))&1)<<(j+low);
    at[u]=y;col[u]|=(y%2)<<depth;
    printf("P^14=%llu P^38=%llu bits 0..38 as low-first hex %llx\n",stop,y,col[u]);fflush(stdout);
  }
  assert((col[0]^col[1])==(1ULL<<depth));
  // Sides read OUT from each cut. Different lengths at the first
  // mismatch give one additional common letter, followed by a mismatch.
  auto lift=[](vector<unsigned char>& side,U start){
    vector<unsigned char> v;v.reserve(2*side.size()+1);
    for(auto l:side){for(U i=0;i<l;i++)v.push_back(start);start=3-start;}
    v.push_back(start); side.swap(v);
  };
  for(U j=0;j<depth;j++){
    U start=1+((col[0]>>j)&1);
    lift(left,3-start);lift(right,start);
  }
  assert(left.size()<at[0]);
  B len=left.size()+right.size();
  printf("left %zu right %zu common length %llu\n",left.size(),right.size(),len);
  printf("start cuts %llu %llu\n",at[0]-left.size(),at[1]-left.size());
  assert((at[0]-left.size())%2!=(at[1]-left.size())%2);
  B image=0;for(auto &side:{&left,&right})for(auto a:*side)image+=a;
  printf("complementary expansion length %llu\n",image);
}
