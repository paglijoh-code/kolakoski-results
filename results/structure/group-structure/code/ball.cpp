// ball.cpp -- exact ball enumeration + simple-random-walk return probabilities
// for groups acting on the binary tree (finite automaton spec) and for P = C2*Z.
// Usage: ball GROUP R [D] [K] [log2 hash size]   (check.sh runs: ball G 16 24 6 26)
//   GROUP in {G, P, basilica, grigorchuk}
//   G  : A = s(A,B), B = s(A^2,B^2)   (Kolakoski decoding group), S = {A,B,A^-1,B^-1}
//   P  : C2*Z with A = s x, B = s x^2 (exact free-product normal forms)
//   basilica: a=(1,b), b=s(1,a);   grigorchuk: a=s, b=(a,c), c=(a,d), d=(1,b), S={a,b,c,d}
// Elements are indexed in BFS order; element i = S[let[i]] o element par[i] (left mult).
// Merging rule: two words are merged ONLY after an exact proof of equality
//   (G: equal C2*Z normal forms, or exact recursive section test; others: exact test).
// Distinctness is certified by a differing image of a level-D vertex.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 u128;

int NS; // number of walk generators (4)
vector<int> invS; vector<int> permS; vector<array<vector<int>,2>> secS;
string GROUP; int D=24, K=6; bool treeMode=true;

// ---------- tree tables ----------
vector<vector<uint32_t>> T; // T[s][x] at level D, x: bit0 = first letter
void build_tables(){
  vector<vector<uint32_t>> prev(NS, vector<uint32_t>(1,0));
  for(int d=1; d<=D; d++){
    size_t n=(size_t)1<<d; vector<vector<uint32_t>> cur(NS, vector<uint32_t>(n));
    for(int s=0;s<NS;s++) for(size_t x=0;x<n;x++){
      uint32_t p=x&1, y=x>>1;
      const vector<int>&w=secS[s][p];
      for(int i=(int)w.size()-1;i>=0;i--) y=prev[w[i]][y];
      cur[s][x]=(permS[s]?(1-p):p) | (y<<1);
    }
    prev.swap(cur);
  }
  T.swap(prev);
}
uint32_t apply_word(const vector<int>&w, uint32_t x){ for(int i=(int)w.size()-1;i>=0;i--) x=T[w[i]][x]; return x; }

// ---------- exact section test ----------
vector<int> freered(const vector<int>&w){ vector<int> st; for(int c:w){ if(!st.empty()&&st.back()==invS[c]) st.pop_back(); else st.push_back(c);} return st; }
int rootperm(const vector<int>&w){ int p=0; for(int c:w) p^=permS[c]; return p; }
vector<int> section(const vector<int>&w,int p){
  int n=w.size(); vector<const vector<int>*> secs(n); int c=p;
  for(int i=n-1;i>=0;i--){ secs[i]=&secS[w[i]][c]; if(permS[w[i]]) c^=1; }
  vector<int> out; for(int i=0;i<n;i++) out.insert(out.end(),secs[i]->begin(),secs[i]->end());
  return freered(out);
}
struct VH{ size_t operator()(const vector<int>&v)const{ u64 h=1469598103934665603ULL; for(int c:v){h^=c+1;h*=1099511628211ULL;} return h;} };
// returns 1 trivial, 0 nontrivial, -1 undecided. depthOut: max depth explored / depth of witness
long EXACT_MAXWORDS=3000000, EXACT_MAXLEN=200000;
int exact_trivial(const vector<int>&w0,long*nwords=nullptr,int*depth=nullptr){
  // For a non-contracting group the word set may be infinite: we explore the
  // section graph (rooted at w0) breadth first. If every reachable reduced word has
  // trivial root permutation and the reachable set is finite (queue empties), the
  // word acts trivially on every level (induction on level). A reachable word with
  // nontrivial root permutation proves nontriviality.
  unordered_set<vector<int>,VH> seen; deque<pair<vector<int>,int>> q;
  vector<int> w=freered(w0); if(w.empty()){ if(nwords)*nwords=0; if(depth)*depth=0; return 1;}
  seen.insert(w); q.push_back({w,0}); int md=0; long tot=0;
  while(!q.empty()){
    auto [x,dd]=q.front(); q.pop_front(); md=max(md,dd);
    if(rootperm(x)){ if(nwords)*nwords=seen.size(); if(depth)*depth=dd; return 0; }
    for(int p=0;p<2;p++){ vector<int> y=section(x,p); if(y.empty()) continue;
      tot+=y.size();
      if((long)y.size()>EXACT_MAXLEN || (long)seen.size()>EXACT_MAXWORDS){ if(nwords)*nwords=seen.size(); if(depth)*depth=dd; return -1; }
      if(seen.insert(y).second) q.push_back({y,dd+1}); }
  }
  if(nwords)*nwords=seen.size(); if(depth)*depth=md; return 1;
}

// ---------- P = C2*Z normal forms ----------
// letters: 0=A=s x, 1=B=s x^2, 2=A^-1=x^-1 s, 3=B^-1=x^-2 s
vector<int> Pnf(const vector<int>&w){ // product w[0] w[1] ... (group product = composition)
  vector<int> e{0};
  auto ms=[&](){ if(e.size()>1 && e.back()==0) e.pop_back(); else e.push_back(0); };
  for(int c:w){ if(c==0){ms(); e.back()+=1;} else if(c==1){ms(); e.back()+=2;} else if(c==2){e.back()-=1; ms();} else {e.back()-=2; ms();} }
  return e;
}

// ---------- ball ----------
vector<uint32_t> par; vector<uint8_t> let; vector<uint32_t> fp; // fp: K per element (tree) or 4 (P hash words)
int FPW;
vector<uint32_t> htab; u64 hmask;
vector<int> word_of(uint32_t i){ vector<int> w; while(i!=0){ w.push_back(let[i]); i=par[i]; } return w; }
u64 hfp(const uint32_t*f){ u64 h=0x9e3779b97f4a7c15ULL; for(int k=0;k<FPW;k++){ h^=f[k]; h*=0xff51afd7ed558ccdULL; h^=h>>32; } return h; }
vector<uint32_t> xs, xs2; // sample points
long n_fpmatch=0, n_Peq=0, n_sec_distinct=0, n_exact_triv=0, n_exact_nontriv=0, n_undec=0;
vector<string> extra_rel; // relators beyond P (G) found exactly
string wstr(const vector<int>&w){ static const char* L[4]={"A","B","a","b"}; static const char* Lg[4]={"a","b","c","d"}; string s; for(int c:w) s+= (GROUP=="grigorchuk"?Lg[c]:L[c]); return s; }

int main(int argc,char**argv){
  GROUP=argv[1]; int R=atoi(argv[2]); if(argc>3) D=atoi(argv[3]); if(argc>4) K=atoi(argv[4]);
  NS=4;
  if(GROUP=="G"){ permS={1,1}; secS={ {vector<int>{0},vector<int>{1}}, {vector<int>{0,0},vector<int>{1,1}} }; }
  else if(GROUP=="basilica"){ permS={0,1}; secS={ {vector<int>{},vector<int>{1}}, {vector<int>{},vector<int>{0}} }; }
  else if(GROUP=="grigorchuk"){ permS={1,0,0,0}; secS={ {vector<int>{},vector<int>{}}, {vector<int>{0},vector<int>{2}}, {vector<int>{0},vector<int>{3}}, {vector<int>{},vector<int>{1}} }; invS={0,1,2,3}; }
  else if(GROUP=="P"){ treeMode=false; }
  if(GROUP=="G"||GROUP=="basilica"||GROUP=="P"){ invS={2,3,0,1};
    if(treeMode){ // derive inverse specs: (s^-1)|_q = inv( s|_{pi(q)} )
      for(int s=0;s<2;s++){ permS.push_back(permS[s]); array<vector<int>,2> a;
        for(int q=0;q<2;q++){ int p = permS[s]?1-q:q; vector<int> w=secS[s][p]; reverse(w.begin(),w.end()); for(int&c:w) c=invS[c]; a[q]=w; }
        secS.push_back(a);} } }
  mt19937_64 rng(12345);
  if(treeMode){ auto t0=chrono::steady_clock::now(); build_tables();
    fprintf(stderr,"tables level %d built %.1fs\n",D,chrono::duration<double>(chrono::steady_clock::now()-t0).count());
    for(int k=0;k<K;k++) xs.push_back(rng()&((1u<<D)-1)); for(int k=0;k<256;k++) xs2.push_back(rng()&((1u<<D)-1)); FPW=K; }
  else FPW=4;
  size_t cap = (size_t)1<<20; // grow
  if(getenv("NRES")) cap=atoll(getenv("NRES")); par.reserve(cap); let.reserve(cap); fp.reserve(cap*(treeMode?K:4));
  size_t HS=(size_t)1<<(argc>5?atoi(argv[5]):24); htab.assign(HS,UINT32_MAX); hmask=HS-1;
  auto fp_of_word=[&](const vector<int>&w, uint32_t*out){ // P mode
    vector<int> e=Pnf(w); u64 h1=1469598103934665603ULL,h2=0x84222325cbf29ce4ULL; for(int c:e){ h1^=(uint32_t)c+0x9e37; h1*=1099511628211ULL; h2+= (u64)(uint32_t)c*0x9E3779B97F4A7C15ULL; h2^=h2>>29; h2*=0xBF58476D1CE4E5B9ULL; }
    out[0]=h1; out[1]=h1>>32; out[2]=h2; out[3]=h2>>32; };
  // identity
  par.push_back(0); let.push_back(255); fp.resize(FPW);
  if(treeMode) for(int k=0;k<K;k++) fp[k]=xs[k]; else fp_of_word({},&fp[0]);
  { u64 h=hfp(&fp[0]); htab[h&hmask]=0; }
  vector<size_t> sph{0,1}; // sphere k = [sph[k], sph[k+1])
  vector<uint32_t> nb; // neighbors for elements of B(R-1)
  vector<uint32_t> tmp(FPW);
  vector<long> extra_edges(R+2,0); // non-tree coincidences per sphere
  for(int k=0;k<R;k++){
    size_t a=sph[k], b=sph[k+1]; nb.resize(b*NS);
    for(size_t i=a;i<b;i++){
      for(int s=0;s<NS;s++){
        if(i>0 && s==invS[let[i]]){ nb[i*NS+s]=par[i]; continue; }
        vector<int> wnew; // lazily built
        if(treeMode){ for(int k2=0;k2<K;k2++) tmp[k2]=T[s][fp[i*FPW+k2]]; }
        else { wnew=word_of(i); wnew.insert(wnew.begin(),s); fp_of_word(wnew,&tmp[0]); }
        u64 h=hfp(&tmp[0]); size_t pos=h&hmask; uint32_t found=UINT32_MAX;
        while(htab[pos]!=UINT32_MAX){
          uint32_t j=htab[pos];
          if(memcmp(&fp[(size_t)j*FPW],&tmp[0],FPW*4)==0){
            n_fpmatch++;
            if(wnew.empty()){ wnew=word_of(i); wnew.insert(wnew.begin(),s);} 
            vector<int> wj=word_of(j);
            if(!treeMode){ if(Pnf(wnew)==Pnf(wj)){ found=j; break;} }
            else {
              bool same=false;
              if(GROUP=="G" && Pnf(wnew)==Pnf(wj)){ n_Peq++; same=true; }
              else {
                bool diff=false; for(uint32_t x:xs2) if(apply_word(wnew,x)!=apply_word(wj,x)){diff=true;break;}
                if(diff) n_sec_distinct++;
                else { vector<int> rel=wnew; for(int t=(int)wj.size()-1;t>=0;t--) rel.push_back(invS[wj[t]]);
                  long nw; int dp; int r=exact_trivial(rel,&nw,&dp);
                  if(r==1){ n_exact_triv++; same=true; if(GROUP=="G"&&extra_rel.size()<200){ extra_rel.push_back(wstr(freered(rel))+"  (closure "+to_string(nw)+" words, depth "+to_string(dp)+")"); } }
                  else if(r==0) n_exact_nontriv++;
                  else { n_undec++; same=true; fprintf(stderr,"UNDECIDED (merged, conditional): %s\n",wstr(freered(rel)).c_str()); }
                }
              }
              if(same){ found=j; break; }
            }
          }
          pos=(pos+1)&hmask;
        }
        if(found==UINT32_MAX){
          size_t n=par.size(); if(n>=UINT32_MAX-1){fprintf(stderr,"overflow\n");return 1;}
          par.push_back(i); let.push_back(s); fp.insert(fp.end(),tmp.begin(),tmp.end());
          htab[pos]=n; nb[i*NS+s]=n;
          if(par.size()*2>HS){ fprintf(stderr,"hash table too full\n"); return 1; }
        } else { nb[i*NS+s]=found; if(found!=par[i]) extra_edges[k]++; }
      }
    }
    sph.push_back(par.size());
    fprintf(stderr,"r=%d |S(r)|=%zu |B(r)|=%zu fpmatch=%ld Peq=%ld secdist=%ld exactT=%ld exactN=%ld undec=%ld\n",k+1,sph[k+2]-sph[k+1],sph[k+2],n_fpmatch,n_Peq,n_sec_distinct,n_exact_triv,n_exact_nontriv,n_undec);
  }
  // output ball
  printf("# group %s R=%d D=%d K=%d\n# r |S(r)| |B(r)| extra_edges_from_S(r)\n",GROUP.c_str(),R,D,K);
  for(int k=0;k<=R;k++) printf("ball %d %zu %zu %ld\n",k,sph[k+1]-sph[k],sph[k+1],k<R?extra_edges[k]:-1L);
  printf("# fpmatch=%ld Peq=%ld secdistinct=%ld exact_trivial=%ld exact_nontrivial=%ld undecided=%ld\n",n_fpmatch,n_Peq,n_sec_distinct,n_exact_triv,n_exact_nontriv,n_undec);
  for(auto&s:extra_rel) printf("extra_relator %s\n",s.c_str());
  fp.clear(); fp.shrink_to_fit(); htab.clear(); htab.shrink_to_fit(); T.clear();
  // walk counts
  size_t N=par.size(); vector<u64> c(N,0), c2(N,0); c[0]=1;
  for(int n=0;n<=R;n++){
    u128 ss=0; for(size_t i=0;i<sph[n+1];i++) ss+=(u128)c[i]*c[i];
    // print exact u128 as decimal
    char buf[64]; int p=63; buf[p]=0; u128 v=ss; if(v==0) buf[--p]='0'; while(v){ buf[--p]='0'+(int)(v%10); v/=10; }
    long double pr=(long double)ss; for(int t=0;t<2*n;t++) pr/=4;
    printf("ret %d %s %.18Le\n",2*n,buf+p,pr);
    if(n==R) break;
    fill(c2.begin(),c2.begin()+sph[n+2],0);
    for(size_t i=0;i<sph[n+1];i++) if(c[i]) for(int s=0;s<NS;s++) c2[nb[i*NS+s]]+=c[i];
    c.swap(c2);
  }
  return 0;
}
