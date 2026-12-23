// Lemma 2(b) of the note on parity columns, by walking along one row (first program).
// After n steps the strings reached are those at all cuts 0..m_n of the word w_n:
// w_1 = (1+u_0), w_{n+1} = expansion of w_n with first letter 1+u_n, plus one letter of the next colour.
// Strings of digits: the first digit is the most significant bit.
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std; typedef uint64_t u64; typedef vector<uint8_t> W;
static vector<uint16_t> tab(int k){ // t[(x-1)*2^k+c] = g_x(c), formula (2)
  vector<uint16_t> t(2,0); // k=0
  for(int j=1;j<=k;j++){ int N=1<<(j-1); vector<uint16_t> s(2*(2*N));
    for(int x=1;x<=2;x++)for(int b=0;b<2;b++)for(int c=0;c<N;c++){int d=c;for(int q=0;q<x;q++)d=t[b*N+d]; s[(x-1)*2*N+b*N+c]=(1-b)*N+d;}
    t=s;} return t;}
static void ext(const W&w,int b,W&o,bool extra){ o.clear(); int c=1+b; for(uint8_t a:w){o.push_back(c); if(a==2)o.push_back(c); c=3-c;} if(extra)o.push_back(c);}
static W word(u64 pre,int n){ // pre: n bits, first = most significant
  W w(1,1+((pre>>(n-1))&1)),o; for(int j=1;j<n;j++){ext(w,(pre>>(n-1-j))&1,o,true);w.swap(o);} return w;}
int main(int argc,char**argv){
  // part 1: strings of l bits from which no path of l-9 steps gives 1^9
  { auto T=tab(9); vector<u64> E; for(u64 i=0;i<511;i++)E.push_back(i);
    printf("strings of l digits from which l-9 steps do not reach 1^9:"); int l=9; while(!E.empty()&&l<40){ int n=l+1-9; vector<u64> F; u64 last=~0ull; W w;
      for(int b=0;b<2;b++)for(u64 u:E){u64 v=((u64)b<<l)|u; u64 p=v>>9; if(p!=last){w=word(p,n);last=p;}
        unsigned c=v&511; bool hit=c==511; for(size_t i=0;!hit&&i<w.size();i++){c=T[(w[i]-1)*512+c];hit=c==511;} if(!hit)F.push_back(v);}
      E.swap(F); l++; printf(" %d:%zu",l,E.size()); fflush(stdout);} puts(""); }
  // part 2: prefix 1^9, 10 free colours, 19 steps; the set reached, and the part of it seen in the expansion of a letter 2
  { auto T=tab(12); vector<uint32_t> st(4096,0); uint32_t tick=0; int me=9999; int mf[4]={9999,9999,9999,9999}; size_t lo=1e9,hi=0;
    for(int q=0;q<1024;q++){ u64 pre=(511ull<<10)|q; W w=word(pre,19),o; lo=min(lo,w.size());hi=max(hi,w.size());
      W f(1,2); for(int j=0;j<11;j++){ext(f,(pre>>(18-j))&1,o,false);f.swap(o);} f.pop_back(); for(int j=11;j<19;j++){ext(f,(pre>>(18-j))&1,o,true);f.swap(o);}
      if(f.size()>w.size()||memcmp(f.data(),w.data(),f.size())){puts("not a prefix");return 1;}
      for(int y=0;y<4096;y++){ tick++; unsigned c=y; int k=1; st[c]=tick; size_t i=0; for(;i<f.size();i++){c=T[(w[i]-1)*4096+c]; k+=st[c]!=tick; st[c]=tick;}
        int g=q>>8; if(k<mf[g])mf[g]=k; for(;i<w.size();i++){c=T[(w[i]-1)*4096+c]; k+=st[c]!=tick; st[c]=tick;} if(k<me)me=k;} }
    printf("cuts in the last row: %zu..%zu\nminima over the expansion of a letter 2, by digits 10,11: %d %d %d %d\nleast number of strings of 12 digits reached: %d\n",lo+1,hi+1,mf[0],mf[1],mf[2],mf[3],me);}
}
