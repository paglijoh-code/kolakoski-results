// Independent convention: first bit is most significant. Iterate 1,22,11,...
// as words under the alternating expansion, then traverse high-bit states.
// g++ -O3 -std=c++17 verify_inventory.cpp -o verify && ./verify
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <utility>
#include <algorithm>
using namespace std;
int main(){
  using U=uint32_t;
  const U n=1u<<28, levels=27, width=1u<<levels;
  vector<unsigned char> word={1,2};
  while(word.size()<n){
    vector<unsigned char> w;w.reserve(min<size_t>(n,2*word.size()));
    for(U i=0;i<word.size()&&w.size()<n;i++)w.insert(w.end(),word[i],1+i%2);
    word.swap(w);
  }
  vector<pair<U,U>> perm(width);
  for(U a=1;a<width;a*=2){
    // Build high half using old second transition, then low half with first transition squared.
    for(U i=0;i<a;i++){
      U y=perm[i].second;perm[i+a]={y,perm[y].second};
    }
    for(U i=0;i<a;i++)perm[i].second=perm[perm[i].first].first;
    for(U i=0;i<a;i++){perm[i].first+=a;perm[i].second+=a;}
  }
  vector<uint64_t> ones(width/64),twos(width/64);
  U x=0;
  for(U i=0;i<n;++i){
    auto &visits=(word[i]==1?ones:twos);
    visits[x/64]|=uint64_t(1)<<(x%64);
    x=(word[i]==1?perm[x].first:perm[x].second);
  }
  for(U l=levels;l>=20;l--){
    U v=0,t=0;
    for(U i=0;i<ones.size();i++){
      v+=__builtin_popcountll(ones[i]|twos[i]);
      t+=__builtin_popcountll(ones[i])+__builtin_popcountll(twos[i]);
    }
    printf("%u %u %u\n",l,v,t);
    for(auto a:{&ones,&twos}){
      for(U i=0;i<a->size();i+=2){
        uint64_t fold=0;
        for(U j=0;j<64;j++)if(((*a)[i+j/32]>>(2*(j%32)))&3)fold|=uint64_t(1)<<j;
        (*a)[i/2]=fold;
      }
      a->resize(a->size()/2);
    }
  }
}
