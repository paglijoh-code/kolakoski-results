// Shared helpers for the independent verification of REVIEW.md section 5.
// Conventions: K_1 K_2 ... = 1 2 2 1 1 2 1 2 2 1 ...; cut i = after the first i letters;
// P(i) = K_1+...+K_i; c_j(i) = P^j(i) mod 2.
// Self-reading model: a letter l at level t sitting just after a level-t cut c
// emits l letters at level t+1, all equal to lam(c mod 2) = (c even ? 1 : 2),
// and advances the level-t cut by one.
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;

// Direct generation: K[1..n] (index 0 unused).
static std::vector<u8> directK(u64 n){
  std::vector<u8> K(n+3);
  K[1]=1; K[2]=2; K[3]=2;
  u64 j=4;
  for(u64 i=3; j<=n; i++){ u8 v = (i&1)?1:2; for(int r=0;r<K[i] && j<=n+2;r++) K[j++]=v; }
  K.resize(n+1);
  return K;
}

// Delta tables. Table m (m bits b_0..b_{m-1}, b_0 least significant), index (l-1)<<m | bits.
// mask: bit k set iff the level-k cut advances by an odd amount (k<m).
// delta[k], k=0..m+1: number of level-k letters in the expansion of one level-0 letter.
struct DTab { int m; std::vector<u32> mask; std::vector<u32> delta; };
static std::vector<DTab> buildDTabs(int D){
  std::vector<DTab> T(D+1);
  for(int m=0;m<=D;m++){
    DTab &t=T[m]; t.m=m; u64 n=2ULL<<m; t.mask.assign(n,0); t.delta.assign(n*(m+2),0);
    for(u64 idx=0; idx<n; idx++){
      int l=(int)(idx>>m)+1; u32 bits=(u32)(idx&((1ULL<<m)-1));
      u32 *d=&t.delta[idx*(m+2)];
      d[0]=1;
      if(m==0){ d[1]=l; t.mask[idx]=0; continue; }
      int lam=(bits&1)?2:1; u32 z=bits>>1, z0=z;
      const DTab &s=T[m-1];
      for(int r=0;r<l;r++){
        u64 j=((u64)(lam-1)<<(m-1))|z;
        const u32 *e=&s.delta[j*(m+1)];
        for(int k=0;k<=m;k++) d[k+1]+=e[k];
        z^=s.mask[j];
      }
      t.mask[idx]=1u|((z^z0)<<1);
      for(int k=0;k<m;k++) if(((t.mask[idx]>>k)&1)!=(d[k]&1)){fprintf(stderr,"parity mismatch\n");exit(1);}
    }
  }
  return T;
}
