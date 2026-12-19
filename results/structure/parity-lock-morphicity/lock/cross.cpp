// Independent composition check of claim 1: P^19(a) by direct generation of K,
// then P^{19+k}(a) = sum over t<=P^19(a) of delta_k(K_t, column of cut t-1), k=1..19,
// with the column (18 bits) carried by the mask table along the directly generated K.
#include "common.h"
int main(){
  const u64 A1=809110, A2=876020; const u64 N=2000000000ULL;
  std::vector<u8> K=directK(N);
  u64 y[2]={A1,A2};
  for(int j=1;j<=19;j++){ u64 s=0,q=1; u64 r[2];
    for(int w=0;w<2;w++){ for(;q<=y[w];q++) s+=K[q]; r[w]=s; }
    y[0]=r[0]; y[1]=r[1]; if(y[1]>N){printf("N too small\n");return 1;}
    printf("direct P^%d: %llu %llu\n",j,(unsigned long long)y[0],(unsigned long long)y[1]); }
  const int m=18; std::vector<DTab> T=buildDTabs(m);
  const DTab &t=T[m];
  u64 acc[m+2]={0}; u32 B=0;
  for(u64 i=1;i<=y[1];i++){
    u64 idx=((u64)(K[i]-1)<<m)|B; const u32*d=&t.delta[idx*(m+2)];
    for(int k=0;k<m+2;k++) acc[k]+=d[k];
    B^=t.mask[idx];
    if(i==y[0]||i==y[1]){ printf("a=%llu:",(unsigned long long)(i==y[0]?A1:A2));
      for(int k=0;k<m+2;k++) printf(" P^%d=%llu",19+k,(unsigned long long)acc[k]); printf("\n"); }
  }
  return 0;
}
