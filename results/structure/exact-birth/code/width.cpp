// Second program for NOTE.md, written independently of certificate.py, from the statements only.
// mode A n:   inequality (1) for all n-tiles U, with a suffix automaton of all (n-1)-tiles (separator symbol).
//             W = sum |U| F(U) / (2*3^n), F(U) = log2|U| - 2(|U|-M)/|U|, M = min(|U|, k(U)+8); also the integer numerator.
// mode B n d: Lemma 3(b) itself: every factor of a d-tile that is a factor of some (d-1)-tile touches at most M(U) blocks.
#include <bits/stdc++.h>
using namespace std;
typedef vector<uint8_t> W8;
// letters 1,2; cols[i] in {1,2} is the colour of the first run of row i+1
static W8 expand(const W8& row,int c,vector<int>* anc,const vector<int>* pa){
    W8 r; if(anc) anc->clear();
    for(size_t i=0;i<row.size();i++){int col=(i%2==0)?c:3-c; for(int t=0;t<row[i];t++){r.push_back(col); if(anc) anc->push_back(pa?(*pa)[i]:(int)i);} }
    return r;
}
static W8 tile(int root,long code,int n){ W8 w{(uint8_t)root}; for(int i=0;i<n;i++) w=expand(w,1+((code>>i)&1),nullptr,nullptr); return w; }
struct SAM{ vector<array<int,3>> nx; vector<int> lk,ln; int last;
  SAM(size_t cap){nx.reserve(cap);lk.reserve(cap);ln.reserve(cap);nx.push_back({-1,-1,-1});lk.push_back(-1);ln.push_back(0);last=0;}
  void add(int ch){int cur=nx.size();nx.push_back({-1,-1,-1});ln.push_back(ln[last]+1);lk.push_back(0);int p=last;
    while(p!=-1&&nx[p][ch]==-1){nx[p][ch]=cur;p=lk[p];}
    if(p!=-1){int q=nx[p][ch]; if(ln[p]+1==ln[q]) lk[cur]=q; else {int cl=nx.size();nx.push_back(nx[q]);ln.push_back(ln[p]+1);lk.push_back(lk[q]);
      while(p!=-1&&nx[p][ch]==q){nx[p][ch]=cl;p=lk[p];} lk[q]=cl;lk[cur]=cl;}}
    last=cur;}
  // ms[e] = longest suffix of w[0..e] that is a factor
  vector<int> ms(const W8& w){vector<int> r(w.size());int v=0,l=0;for(size_t e=0;e<w.size();e++){int ch=w[e]-1;
      while(v&&nx[v][ch]==-1){v=lk[v];l=ln[v];} if(nx[v][ch]!=-1){v=nx[v][ch];l++;} r[e]=l;} return r;}
};
static SAM* build(int n){ size_t tot=0; vector<W8> ts; for(int root=1;root<=2;root++) for(long c=0;c<(1L<<n);c++){ts.push_back(tile(root,c,n));tot+=ts.back().size()+1;}
  SAM* s=new SAM(2*tot+4); for(auto& t:ts){for(auto x:t) s->add(x-1); s->add(2);} return s;}
int main(int argc,char**argv){
  string mode=argv[1];
  if(mode=="A"){int D=atoi(argv[2]); SAM* s=build(D-1);
    long double Wsum=0; long double sites=0; __int128 num=0; map<pair<int,int>,long> hist;
    for(int root=1;root<=2;root++) for(long c=0;c<(1L<<D);c++){W8 u=tile(root,c,D);auto m=s->ms(u);int k=*max_element(m.begin(),m.end());
      int N=u.size(),M=min(N,k+8); hist[{N,M}]++; sites+=N; Wsum+=N*(log2l((long double)N))-2.0L*(N-M);
      long e; if((N&(N-1))==0) e=1024L*__builtin_ctz(N); else e=(long)ceill(1024.0L*log2l((long double)N));
      num+=(__int128)N*e-2048L*(N-M);}
    long double W=Wsum/sites, rhs=D*log2l(1.5L)-0.02L;
    printf("D %d sites %.0Lf (2*3^D = %.0f) W %.10Lf  D log2(3/2) - 1/50 = %.10Lf  margin %.6Lf\n",D,sites,2*pow(3,D),W,rhs,rhs-W);
    printf("integer numerator (log2 n rounded up to 1/1024) %lld over 1024*sites = %.0Lf\n",(long long)num,1024*sites);
    long cap=0; for(auto&kv:hist) if(kv.first.second==kv.first.first) cap+=kv.second; printf("tiles with M=|U| (cap active): %ld of %ld\n",cap,2L<<D);
  } else { int D=atoi(argv[2]),d=atoi(argv[3]),h=d-D; SAM* old=build(d-1); SAM* top=build(D-1);
    long viol=0,tight=0,tiles=0,capped=0; int worst=-1000,fr=-1000;
    for(int root=1;root<=2;root++) for(long c=0;c<(1L<<d);c++){
      W8 u{(uint8_t)root}; for(int i=0;i<D;i++) u=expand(u,1+((c>>i)&1),nullptr,nullptr);
      auto mu=top->ms(u);int k=*max_element(mu.begin(),mu.end());int M=min((int)u.size(),k+8);
      vector<int> anc(u.size()); iota(anc.begin(),anc.end(),0); W8 w=u; vector<int> a2;
      for(int i=D;i<d;i++){ w=expand(w,1+((c>>i)&1),&a2,&anc); anc=a2; }
      auto ms=old->ms(w); int mx=0;
      for(size_t e=0;e<w.size();e++) if(ms[e]) mx=max(mx,anc[e]-anc[e-ms[e]+1]+1);
      tiles++; if(M==(int)u.size()) capped++; fr=max(fr,mx-k); if(mx>M) viol++; if(mx==M) tight++; worst=max(worst,mx-M);}
    printf("D %d d %d h %d: %ld d-tiles (cap |U| active in %ld), violations %ld, attained %ld, max(touched - M) = %d, max(touched - k) = %d\n",D,d,h,tiles,capped,viol,tight,worst,fr);}
}
