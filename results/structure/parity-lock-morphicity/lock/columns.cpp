// Claim 3: distinct columns (c_0..c_{d-1}) and distinct (letter, column) pairs over the
// cuts i = 0..2^28-1, where the letter is K_{i+1}; d = 20..27. Mask-only tables built
// independently of common.h's delta tables; columns carried incrementally.
#include "common.h"
#include <cstring>
#include <random>
static int popc(const std::vector<u64>&v){ long s=0; for(u64 w:v) s+=__builtin_popcountll(w); return (int)s; }
int main(){
  const int M=27; const u64 NC=1ULL<<28;
  // mask tables: Q_m[(l-1)<<m | bits] = xor applied to the m column bits when the cut advances over letter l
  std::vector<u32> prev(2,0), cur; // m=0: no bits
  for(int m=1;m<=M;m++){
    cur.assign(2ULL<<m,0);
    for(u64 idx=0;idx<(2ULL<<m);idx++){
      int l=(int)(idx>>m)+1; u32 bits=(u32)(idx&((1ULL<<m)-1));
      u32 lamsel = bits&1;              // emitted letter 1 if b_0=0 else 2
      u32 z=bits>>1, z0=z;
      for(int r=0;r<l;r++) z^=prev[((u64)lamsel<<(m-1))|z];
      cur[idx]=1u|((z^z0)<<1);
    }
    prev.swap(cur);
  }
  std::vector<u32>&Q=prev; cur.clear(); cur.shrink_to_fit();
  // spot test vs naive recursion
  std::mt19937_64 rng(7);
  for(int s=0;s<2000;s++){ u64 idx=rng()%(2ULL<<M); int l=(int)(idx>>M)+1; u64 b=idx&((1ULL<<M)-1), b0=b;
    struct R{ static void go(int t,int l,u64&b){ if(t==M) return; int lam=((b>>t)&1)?2:1; b^=1ULL<<t; for(int r=0;r<l;r++) go(t+1,lam,b);} };
    R::go(0,l,b); if((b^b0)!=Q[idx]){printf("MASK27 FAIL\n");return 1;} }
  printf("depth-27 mask table: 2000 random entries match naive recursion\n");
  std::vector<u8> K=directK(NC+1);
  std::vector<std::vector<u64>> col(M+1), pr(M+1);
  for(int d=20;d<=M;d++){ col[d].assign(((1ULL<<d)+63)/64,0); pr[d].assign(((2ULL<<d)+63)/64,0); }
  long nb20=0; u64 full20=0; long left20=2L<<20;
  u64 c=0, chk=0;
  for(u64 i=0;i<NC;i++){
    int l=K[i+1];
    if(i<=876020) chk+=(c&((1ULL<<27)-1))*(i+1);
    for(int d=20;d<=M;d++){ u64 z=c&((1ULL<<d)-1); col[d][z>>6]|=1ULL<<(z&63);
      u64 p=((u64)(l-1)<<d)|z; u64 &w=pr[d][p>>6]; u64 bit=1ULL<<(p&63);
      if(d==20 && !(w&bit)){ if(--left20==0) full20=i+1; }
      w|=bit; }
    c^=Q[((u64)(l-1)<<M)|c];
    if(i+1==(1ULL<<24)||i+1==(1ULL<<25)||i+1==(1ULL<<26)||i+1==(1ULL<<27)){
      printf("after %llu cuts:",(unsigned long long)(i+1)); for(int d=20;d<=M;d++) printf(" d%d:%d/%d",d,popc(col[d]),popc(pr[d])); printf("\n"); fflush(stdout);}
  }
  printf("checksum27 %llu (cuts 0..876020)\n",(unsigned long long)chk);
  printf("20-bit (letter,column) pairs all present first at cut number %llu (initial cut counted as 1)\n",(unsigned long long)full20);
  printf("final over cuts 0..2^28-1\n d columns pairs\n");
  for(int d=20;d<=M;d++) printf("%d %d %d\n",d,popc(col[d]),popc(pr[d]));
  return 0;
}
