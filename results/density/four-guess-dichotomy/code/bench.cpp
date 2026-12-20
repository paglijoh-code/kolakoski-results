// Four-guess benchmark on the source row I_46 of the Kolakoski sequence (numerical remark of NOTE.md).
// For each depth n in {12,14,16,18,20} and selector height h = 6 it computes, for every 6-key y,
// the four-guess miss rate R(y) of NOTE.md (1) on the terminal row I_{46+n} (column K) and under
// the symmetric law nu, where every typed n-key occurs once before length weighting (column H).
// Output (stderr), per n: n, terminal sites, min_y R (K, H), length-weighted mean of R(y) (K, H),
// the pooled miss rate with no selector (K, H), the minimising y (K, H), R at y = 37 and y = 30
// (K, H each), V_6 (K, H) and the weighted statistic Z of Theorem 1a (K, H).
// Build: g++ -O3 -std=c++17 bench.cpp -o bench ; run: ./bench 2> out
// Extracted from the refereed program: the Table structure and the benchmark routine, unchanged, plus a one-line driver.
#include <bits/stdc++.h>
using namespace std;
using u=uint32_t; using Z=uint64_t;
struct Table {
 vector<u>L{1,1},T{0,1}; int n=0;
 void grow(int h){while(n<h){
  u m=L.size();vector<u> l(2*m),t(2*m);
  for(u i=0;i<m;++i){
   l[i]=L[i];l[m+i]=L[i]+L[T[i]];
   t[2*i]=2*T[i]+(L[i]&1);t[2*i+1]=t[2*i]^1;
  }
  L.swap(l);T.swap(t);++n;
 }}
};
using Word=vector<unsigned char>;
// Equal multiplicity of all typed n-keys is exactly the fair site benchmark after weighting.
// Two counts per phase prefix and h-key, streamed by groups of eight.
void benchmark(){
 Word K{1,2,2};vector<u> U{2,3};
 for(int g=1;g<=46;g++){
  for(u i=U[g-1];i<U[g];i++)K.insert(K.end(),K[i],1+(i&1));
  U.push_back(K.size());
 }
 Table t,s;s.grow(6);u M=64;
 cerr<<"n sites_h6 minK minH meanK meanH rawK rawH argK argH K_y37 H_y37 K_y30 H_y30 V_K V_H weightedK weightedH\n";
 for(int n:{12,14,16,18,20}){
  t.grow(n);u N=1u<<n,v=0;vector<Z> c(2*N);
  for(u i=0;i<U[47];i++){
   u y=(K[i]-1)*N+v;if(i>=U[46])c[y]++;
   v=t.T[y]%N;
  }
  Z bad[2][129]={},den[2][129]={};
  for(u base=0;base<N;base+=8){
   Z freq[2][129][8]={};
   for(u a=0;a<2;a++){
    // Eight starts share the expanded source down to level 6.
    Word w{(unsigned char)(1+a)};
    for(int j=n-1;j>=6;j--){
     Word d;d.reserve(2*w.size());int col=(base>>j)&1;
     for(auto h:w){d.insert(d.end(),h,1+col);col^=1;}
     w.swap(d);
    }
    for(u r=0;r<8;r++){
     u p=(base+r)%M,y=N*a+base+r;Z len=0;
     for(auto h:w){
      u b=(h-1)*M+p;
      freq[0][b][r]+=c[y];freq[1][b][r]++;
      len+=s.L[b];p=s.T[b]%M;
     }
     assert(len==t.L[y]);
     freq[0][128][r]+=c[y]*len;freq[1][128][r]+=len;
    }
   }
   for(int i=0;i<2;i++)for(int l=0;l<=128;l++){
    auto z=freq[i][l];sort(z,z+8);
    bad[i][l]+=accumulate(z,z+4,Z(0));den[i][l]+=accumulate(z,z+8,Z(0));
   }
  }
  int arg[2]={};double low[2]={1,1},avg[2]={};
  for(int i=0;i<2;i++){
   Z chk=0;
   for(int l=0;l<128;l++){
    assert(den[i][l]);chk+=s.L[l]*den[i][l];
    if(i==1)assert(den[i][l]==Z(llround(pow(3.,n-6))));
    avg[i]+=double(s.L[l]*bad[i][l])/den[i][128];if(low[i]>double(bad[i][l])/den[i][l]){arg[i]=l;low[i]=double(bad[i][l])/den[i][l];}
   }assert(chk==den[i][128]);
  }
  double V[2]={},weighted[2]={};
  for(int l=0;l<128;l++){
   Word w{(unsigned char)(1+(l>>6))};
   for(int j=5;j>=0;j--){
    Word z;int col=(l>>j)&1;
    for(auto x:w){z.insert(z.end(),x,col+1);col^=1;} w.swap(z);
   }
   assert(w.size()==s.L[l]);int charge=0;
   for(auto x:w)charge+=x==2?1:-1;
   double factor=double(charge*charge)/s.L[l];
   for(int i=0;i<2;i++){
    V[i]+=factor*den[i][l];weighted[i]+=factor*bad[i][l];
   }
  }
  cerr<<n<<" "<<den[0][128]<<" "<<setprecision(9)<<low[0]<<" "<<low[1]<<" "<<avg[0]<<" "<<avg[1]<<" "<<double(bad[0][128])/den[0][128]<<" "<<double(bad[1][128])/den[1][128]<<" "<<arg[0]<<" "<<arg[1];
  for(int y:{37,30})for(int i=0;i<2;i++)cerr<<" "<<double(bad[i][y])/den[i][y];
  for(int i=0;i<2;i++)cerr<<" "<<V[i]/den[i][128];
  for(int i=0;i<2;i++)cerr<<" "<<weighted[i]/V[i];
  cerr<<"\n";
 }
}

int main(){benchmark();return 0;}
