// Claims 1 and 2: columns of cuts 809110 / 876020 to depth 39, P^j values, and the
// long opposite-parity factor read letter by letter from K near 4e12.
#include "common.h"
#include <cstring>
#include <random>
#include <string>
const int D=21;          // deepest table
const int NB=40;         // track bits b_0..b_39
const int NP=NB+2;       // P[0..41]
std::vector<DTab> T;
u64 P[NP]; u64 B;

static void adv(int t,int l){
  int m=NB-t;
  if(m<=D){
    u64 idx=((u64)(l-1)<<m)|((B>>t)&((1ULL<<m)-1));
    const u32 *d=&T[m].delta[idx*(m+2)];
    for(int k=0;k<=m+1;k++) P[t+k]+=d[k];
    B^=(u64)T[m].mask[idx]<<t; return;
  }
  int lam=((B>>t)&1)?2:1; P[t]++; B^=1ULL<<t;
  for(int r=0;r<l;r++) adv(t+1,lam);
}
// naive expansion (no tables): records node letters at levels 38 and 39
static std::vector<u8> W38,W39; 
static void expand(int t,int l,u64 &bits){
  if(t==38) W38.push_back(l);
  if(t==39){ W39.push_back(l); bits^=1ULL<<39; return; }
  int lam=((bits>>t)&1)?2:1; bits^=1ULL<<t;
  for(int r=0;r<l;r++) expand(t+1,lam,bits);
}
// naive: one letter expanded m levels with given bits; returns deltas and new bits
static void naive(int t,int l,int m,u64 &bits,std::vector<u64>&d){
  d[t]++; if(t==m+1) return;
  if(t==m){ d[m+1]+=l; return; }
  int lam=((bits>>t)&1)?2:1; bits^=1ULL<<t;
  for(int r=0;r<l;r++) naive(t+1,lam,m,bits,d);
}
struct State{ u64 P[NP]; u64 B; };

int main(){
  T=buildDTabs(D);
  // (a) unit test of every table against naive recursion
  std::mt19937_64 rng(12345); long tests=0;
  for(int m=0;m<=D;m++) for(int s=0;s<(m<=12?(2<<m):4000);s++){
    u64 idx = (m<=12)? (u64)s : rng()%(2ULL<<m);
    int l=(int)(idx>>m)+1; u64 bits=idx&((1ULL<<m)-1), b0=bits;
    std::vector<u64> d(m+2,0); naive(0,l,m,bits,d);
    for(int k=0;k<=m+1;k++) if(d[k]!=T[m].delta[idx*(m+2)+k]){printf("TABLE FAIL m=%d\n",m);return 1;}
    if((bits^b0)!=T[m].mask[idx]){printf("MASK FAIL m=%d\n",m);return 1;}
    tests++;
  }
  printf("table unit tests vs naive recursion: %ld passed\n",tests);
  const u64 A1=809110, A2=876020;
  // (b) direct K and direct P^j streams for model validation
  const u64 N=400000000ULL;
  std::vector<u8> K=directK(N);
  u64 x[NP]; memset(x,0,sizeof x); int jmax=0; // direct x[j]=P^j(i) while <= N
  memset(P,0,sizeof P); B=0;
  std::vector<State> save1, save2; // cuts A-8..A+8
  u64 chk=0; long dchecks=0;
  for(u64 i=0;;i++){
    // compare state at cut i
    for(int j=0;j<NP;j++){ if(x[j]>N) break; if(x[j]!=P[j]){printf("DIRECT FAIL i=%llu j=%d\n",(unsigned long long)i,j);return 1;} dchecks++; if(j>jmax) jmax=j; }
    for(int j=0;j<NB;j++) if(((P[j]&1))!=((B>>j)&1)){printf("BIT FAIL\n");return 1;}
    if(i<=876020) chk += (B&((1ULL<<27)-1))*(i+1);
    State s; memcpy(s.P,P,sizeof P); s.B=B;
    if(i+8>=A1 && i<=A1+8) save1.push_back(s);
    if(i+8>=A2 && i<=A2+8) save2.push_back(s);
    if(i==A2+8) break;
    int l=K[i+1];
    adv(0,l);
    // direct streams
    u64 prev=x[0]; x[0]=i+1;
    for(int j=1;j<NP;j++){ u64 old=x[j]; if(x[j-1]>N){ x[j]=~0ULL>>1; continue;} u64 s2=0; for(u64 q=prev+1;q<=x[j-1];q++) s2+=K[q]; x[j]+=s2; prev=old; }
  }
  printf("direct-generation comparisons of P^j(i), i<=%llu: %ld passed (levels up to %d where P^j<=4e8)\n",(unsigned long long)(A2+8),dchecks,jmax);
  printf("checksum27 %llu (cuts 0..876020)\n",(unsigned long long)chk);
  const State &s1=save1[8], &s2=save2[8];
  for(int w=0;w<2;w++){ const State&s=w?s2:s1; u64 a=w?A2:A1;
    printf("cut %llu: K_a=%d K_a+1=%d\n",(unsigned long long)a,K[a],K[a+1]);
    for(int j=0;j<NP;j++) printf("  P^%d = %llu\n",j,(unsigned long long)s.P[j]);
    printf("  low39 bits hex %llx ; low40 %llx\n",(unsigned long long)(s.B&((1ULL<<39)-1)),(unsigned long long)s.B);
  }
  u64 diff=s1.B^s2.B; int fd=0; while(!((diff>>fd)&1)) fd++;
  printf("first differing column bit: %d\n",fd);
  // (c) claim 2: expand top letters A-8+1 .. A+8 to levels 38/39
  std::vector<u8> V38[2],V39[2]; u64 st38[2],st39[2];
  for(int w=0;w<2;w++){ const std::vector<State>&sv=w?save2:save1; u64 a=w?A2:A1;
    W38.clear(); W39.clear(); u64 bits=sv[0].B;
    for(u64 i=a-8;i<a+8;i++) expand(0,K[i+1],bits);
    if(bits!=sv[16].B){printf("EXPAND STATE FAIL\n");return 1;}
    if(sv[0].P[38]+W38.size()!=sv[16].P[38] || sv[0].P[39]+W39.size()!=sv[16].P[39]){printf("EXPAND LEN FAIL\n");return 1;}
    V38[w]=W38; V39[w]=W39; st38[w]=sv[0].P[38]; st39[w]=sv[0].P[39];
    printf("window %d: level-38 positions %llu..%llu, level-39 %llu..%llu\n",w,(unsigned long long)st38[w]+1,(unsigned long long)(st38[w]+W38.size()),(unsigned long long)st39[w]+1,(unsigned long long)(st39[w]+W39.size()));
  }
  // anchor: the cut P^38(a) in both
  u64 c1=s1.P[38]-st38[0], c2=s2.P[38]-st38[1];
  long left=0; while(c1-left>0 && c2-left>0 && V38[0][c1-left-1]==V38[1][c2-left-1]) left++;
  long right=0; while(c1+right<V38[0].size() && c2+right<V38[1].size() && V38[0][c1+right]==V38[1][c2+right]) right++;
  bool edgeL = c1-left>0 && c2-left>0, edgeR = c1+right<V38[0].size() && c2+right<V38[1].size();
  u64 f1=s1.P[38]-left, f2=s2.P[38]-left;
  printf("maximal common factor through P^38(a): left %ld right %ld total %ld (mismatch seen inside window: L=%d R=%d)\n",left,right,left+right,edgeL,edgeR);
  printf("starts at cuts %llu (%s) and %llu (%s)\n",(unsigned long long)f1,f1&1?"odd":"even",(unsigned long long)f2,f2&1?"odd":"even");
  if(edgeL) printf("left neighbours K[%llu]=%d K[%llu]=%d\n",(unsigned long long)f1,V38[0][c1-left-1],(unsigned long long)f2,V38[1][c2-left-1]);
  if(edgeR) printf("right neighbours K[%llu]=%d K[%llu]=%d\n",(unsigned long long)(f1+left+right+1),V38[0][c1+right],(unsigned long long)(f2+left+right+1),V38[1][c2+right]);
  // complementary match at level 39 around the image of the factor
  u64 L=left+right; u64 g1=0,g2=0; // P(f) = st39 + sum of level-38 letters before f
  for(u64 q=0;q<c1-left;q++) g1+=V38[0][q];
  for(u64 q=0;q<c2-left;q++) g2+=V38[1][q];
  u64 e=0; for(u64 q=c1-left;q<c1-left+L;q++) e+=V38[0][q];
  u64 h1=g1, h2=g2; // window indices at level 39 of cut P(f)
  long cl=0; while(h1-cl>0&&h2-cl>0&&V39[0][h1-cl-1]+V39[1][h2-cl-1]==3) cl++;
  long cr=0; while(h1+cr<V39[0].size()&&h2+cr<V39[1].size()&&V39[0][h1+cr]+V39[1][h2+cr]==3) cr++;
  printf("image of factor at level 39: length %llu at cuts %llu and %llu\n",(unsigned long long)e,(unsigned long long)(st39[0]+g1),(unsigned long long)(st39[1]+g2));
  printf("maximal complementary match containing it: %ld left + %ld right = %ld, starting at cuts %llu and %llu (edges seen: %d %d)\n",cl,cr,cl+cr,
    (unsigned long long)(st39[0]+g1-cl),(unsigned long long)(st39[1]+g2-cl),(int)(h1-cl>0&&h2-cl>0),(int)(h1+cr<V39[0].size()&&h2+cr<V39[1].size()));
  return 0;
}
