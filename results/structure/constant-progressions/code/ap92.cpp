// c++ -std=c++17 -O3 ap92.cpp -o ap92 && ./ap92
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <cstdint>
#include <algorithm>
using namespace std;
struct State{
 // 0 empty. Otherwise sign = letter (positive for 1).
 // Absolute value 1 initial single, 2 later single, 3 double.
 array<int8_t,64> q{};
 bool append(int a){
  for(auto& v:q){
   int s=(a==1?1:-1);
   if(v==0){v=s;return true;}
   if(v*s>0){
    if(v*s==3)return false;
    v=3*s;a=2;
   }else{
    int old=v*s;v=2*s;
    if(old!=-2)return true;
    a=1;
   }
  }
  // Testing fewer derivative levels only enlarges the language.
  return true;
 }
};
struct Test{
 int d,best=0,depth=0;
 uint64_t nodes=0,words=0;
 string path,witness;
 void dfs(const State& p){
  ++nodes;int i=path.size();depth=max(depth,i);
  if(i%d==1){
   int m=(i-1)/d+1;
   if(best<m){best=m;words=0;witness=path;}
   if(m==best)words++;
  }
  assert(i<5000);
  for(int x=1;x<=(i%d==0?1:2);x++){
   State t=p;
   if(!t.append(x))continue;
   path.push_back('0'+x);dfs(t);path.pop_back();
  }
 }
};
int main(){
 for(int d:{9,27}){
  Test t{d};t.dfs(State{});
  cout<<"d "<<d<<" best "<<t.best<<" anchored_words "<<t.words<<" nodes "<<t.nodes<<" depth "<<t.depth<<endl;
  cout<<t.witness<<endl;
 }
}
