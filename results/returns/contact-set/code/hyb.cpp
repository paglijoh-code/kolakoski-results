// Exact l_h(2,v) for a single ray v via explicit top rows + depth-T tables.
// Usage: hyb T ray h1 h2 ...   (ray as string over {1,2}; needs length >= max h)
// Prints for each h: l_h as decimal (long double) and exact numerator/3^h? (numerator printed as hex-free decimal via __int128)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
static string u128s(u128 x){ if(!x) return "0"; string s; while(x){ s.push_back('0'+(int)(x%10)); x/=10;} reverse(s.begin(),s.end()); return s; }
int T;
vector<uint32_t> G[2]; vector<uint64_t> M[2]; vector<uint32_t> LEN[2];
void build(){
  G[0]={0};G[1]={0}; M[0]={0}; M[1]={1}; LEN[0]={1}; LEN[1]={1};
  uint64_t p3=1;
  for(int n=1;n<=T;n++){ size_t h=1u<<(n-1); p3*=3;
    vector<uint32_t> g0(2*h),g1(2*h),L0(2*h),L1(2*h); vector<uint64_t> m0(2*h),m1(2*h);
    for(size_t u=0;u<h;u++){
      // first digit 1 (j=0)
      g0[u]=h|G[0][u]; g1[u]=h|G[0][G[0][u]];
      m0[u]=2*M[0][u]; uint64_t s=2*(M[0][u]+M[0][G[0][u]]); m1[u]=max(p3,s);
      L0[u]=LEN[0][u]; L1[u]=LEN[0][u]+LEN[0][G[0][u]];
      // first digit 2 (j=1)
      g0[h+u]=G[1][u]; g1[h+u]=G[1][G[1][u]];
      m0[h+u]=2*M[1][u]; s=2*(M[1][u]+M[1][G[1][u]]); m1[h+u]=max(p3,s);
      L0[h+u]=LEN[1][u]; L1[h+u]=LEN[1][u]+LEN[1][G[1][u]];
    }
    G[0].swap(g0);G[1].swap(g1);M[0].swap(m0);M[1].swap(m1);LEN[0].swap(L0);LEN[1].swap(L1);
  }
}
uint32_t enc(const string&v,int from){ uint32_t x=0; for(int k=0;k<T;k++){ x=(x<<1)|(v[from+k]=='2'); } return x; }
int main(int argc,char**argv){
  T=atoi(argv[1]); string v=argv[2]; build();
  for(int ai=3;ai<argc;ai++){
    int h=atoi(argv[ai]); int J=h-T; if(J<0){printf("h<T\n");continue;}
    if((int)v.size()<h){printf("ray too short for h=%d\n",h);continue;}
    // rows
    vector<vector<uint8_t>> W(J+1); W[0]={1}; // letter bit: 0->1, 1->2 ; root is 2
    for(int j=0;j<J;j++){ int c=v[j]-'1'; auto&o=W[j+1]; o.reserve(W[j].size()*2); for(uint8_t x:W[j]){ o.push_back(c); if(x) o.push_back(c); c^=1; } }
    // leaves
    size_t LJ=W[J].size(); vector<u128> R(LJ); uint32_t r=enc(v,J); uint64_t Lh=0;
    for(size_t i=0;i<LJ;i++){ int c=W[J][i]; R[i]=M[c][r]; Lh+=LEN[c][r]; r=G[c][r]; }
    u128 p3=1; for(int k=0;k<T;k++) p3*=3;
    for(int j=J-1;j>=0;j--){ p3*=3; vector<u128> Rn(W[j].size()); size_t pos=0;
      for(size_t i=0;i<W[j].size();i++){ int run=W[j][i]?2:1; u128 s=0; for(int t=0;t<run;t++) s+=R[pos++]; s*=2; u128 base=W[j][i]?p3:0; Rn[i]=s>base?s:base; }
      R.swap(Rn); }
    long double val=(long double)R[0]/(long double)p3;
    printf("h=%d l_h=%.12Lf num=%s L_h=%llu Z_h=%.9Lf\n",h,val,u128s(R[0]).c_str(),(unsigned long long)Lh,(long double)Lh*powl(2.0L/3,h));
    fflush(stdout);
  }
}
