// Remark 8.2, second program: the least depth D(t) from which every tile over 2 has two cuts whose phases of
// depth t + 1 agree in exactly the first t bits.  g++ -O3 -std=c++17 exact_forks_reversal.cpp ; ./a.out t   (2 <= t <= 17)
// It keeps only the lists for tiles over 2.  A candidate needs one lookup (the leading 2 of row 1 or of row 2) and is
// then decided by a scan of all cuts of its tile.  Only strings with second bit 1 are searched; the others are their
// images under the reversal of Lemma G.1.  The last two bits are free, so one string of four is stored.
// Output as in exact_forks.cpp: 2, t, j, |A_j|, |B_j|, first string of A_j.  Here |B_j| is not counted on its own; it
// is computed from |B_{j+1}| = |B_j| + |A_j|.  The strings of the last nonempty row go to standard error.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
using Digit=uint16_t;
using Tail=vector<Digit>; // last two bits omitted
using Lists=vector<Tail>; // index by directive
using U=uint64_t;
string word(U u,int n){
 string s;
 while(n--)s+=char('1'+((u>>n)&1));
 return s;
}
int main(int argc,char **argv){
 if(argc!=2)return 1;
 int t=atoi(argv[1]);
 if(t<2||t>17)return 1;
 int h=t+1,mask=(1<<h)-1;
 // Crossing maps, one combined table for both letters.
 vector<int> g={0,0};
 for(int r=0;r<h;++r){
  vector<int> f;
  for(int i:{0,1})for(int v=0;v<(1<<r);v++){
   int u=g[2*v+i];
   f.push_back(((1-i)<<r)+u);
   f.push_back(((1-i)<<r)+g[2*u+i]);
  }
  g.swap(f);
 }
 for(int i=0;i<=mask;i++)for(int b:{0,1})assert(g[2*(mask^g[2*i+b])+b]==(mask^i));
 vector<unsigned> seen(1<<t);
 unsigned tag=0;
 Lists prev,older;
 U B=1<<h;
 vector<U> last;
 int lastJ=-1;
 for(int j=0;j<=24;j++){
  Lists cur(1<<j);
  if(!j){
   for(int i=0;i<=mask;i+=4)cur[0].push_back(i>>2);
  }else for(int d=0;d<(1<<j);d++){
   if(j>=2&&!(d&(1<<(j-2))))continue; // reverse partner
   int skip=(j==1||(d>>(j-1)))?1:2;
   const auto &src=(skip==1?prev:older)[d&((1<<(j-skip))-1)];
   if(src.empty())continue;
   // Expand (zero encodes a 1). In reverse order, the final letter
   // of each expansion is the first output digit of that row.
   int rev=0;
   string tile(1,1),buf;
   for(int k=j-1;k>=0;k--){
    int i=(d>>k)&1;
    buf.clear();
    for(char c:tile){buf.append(c+1,char(i));i^=1;}
    rev=2*rev+(i^1);tile.swap(buf);
   }
   assert(j<2||!(rev&(1<<(j-2))));
   Tail &a=cur[d],&b=cur[rev];
   for(int v:src){
    tag+=2;
    if(!tag){fill(seen.begin(),seen.end(),0);tag=2;}
    int x=v<<2;
    bool ok=true;
    seen[x>>1]=tag;
    for(char c:tile){
     x=g[2*x+c];
     unsigned val=tag+(x&1);
     if(seen[x>>1]==(val^1)){ok=false;break;}
     seen[x>>1]=val;
    }
    if(ok){
     a.push_back(v);
     if(j>=2)b.push_back((x^mask)>>2);
    }
   }
  }
  U count=0,first=0;
  for(int d=0;d<(1<<j);d++)if(!cur[d].empty()){
   if(!count)first=(U(d)<<h)+4ULL*(*min_element(cur[d].begin(),cur[d].end()));
   count+=4*cur[d].size();
  }
  printf("2 %d %d %llu %llu %s\n",t,j,(unsigned long long)count,(unsigned long long)B,
         count?word(first,j+h).c_str():"-");
  fflush(stdout);
  if(count){
   lastJ=j;last.clear();
   if(count<=400000)for(int d=0;d<(1<<j);d++)
    for(int v:cur[d])last.push_back((U(d)<<h)+4ULL*v);
  }
  if(j>=lastJ+2){
   if(last.empty())return 3;
   sort(last.begin(),last.end());
   assert(adjacent_find(last.begin(),last.end())==last.end());
   for(U v:last)fprintf(stderr,"%d %d %s\n",t,lastJ,word(v,lastJ+h).c_str());
   return 0;
  }
  B+=count;
  older=std::move(prev);prev=std::move(cur);
 }
 return 2;
}
