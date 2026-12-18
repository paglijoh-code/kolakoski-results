// g++ -std=c++17 -O3 -march=native -fopenmp pinned.cpp -o pinned
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using W=uint32_t;
using Pair=array<W,2>;
const int T=23;
vector<Pair> G,Q;
inline U mask(int n){return (1ULL<<n)-1;}
void init(){
 G.resize(1);
 for(int d=1;d<=T;d++){
  vector<Pair>A(1<<d);
  for(W x=0;x<A.size();x++){
   W b=x&1,t=G[x>>1][b]; A[x]={1-b+2*t,1-b+2*G[t][b]};
  }
  G.swap(A);
 }
 Q.resize(1<<T);
 for(W i=0;i<G.size();i++)for(int b=0;b<2;b++)Q[G[i][b]][b]=i;
}
template<bool back> U step(U x,int a,int n){
 if(n<=T)return (back?Q:G)[x&mask(n)][a]&mask(n);
 int b=back^(x&1);
 U z=step<back>(x>>1,b,n-1);
 if(a)z=step<back>(z,b,n-1);
 return 2*z+(back?b:1-b);
}
string R(const string& w,int b){
 string v;v.reserve(2*w.size());
 for(char c:w){v.push_back('1'+b);if(c=='2')v.push_back('1'+b);b^=1;}
 return v;
}
struct site{int a,x;string p;};
struct gap{string u;vector<site> s;};
vector<gap> gaps(){
 map<string,vector<site>> m;
 for(int a:{1,2})for(int x=0;x<128;x++){
  string w(1,'0'+a);
  for(int j=0;j<7;j++)w=R(w,(x>>j)&1);
  for(int i=0;i<w.size();i++)for(int k=i+2;k<w.size();k+=2)
   if(w[i]==w[k])m[w.substr(i,k-i)].push_back({a,x,w.substr(0,i)});
 }
 vector<gap> v;
 for(auto &p:m)v.push_back({p.first,p.second});
 assert(v.size()==1036);
 return v;
}
bool fixed(const string& u,U x,int n){
 U z=x;for(char c:u)z=step<false>(z,c-'1',n);return z==x;
}
// y is the parent tile type from the first 7 bits and the shift by prefix p.
U parent(const site &s,U x,int b){
 if(b<=7)return s.x&mask(b);
 U z=x&mask(b-7);
 for(auto it=s.p.rbegin();it!=s.p.rend();it++)z=step<true>(z,*it-'1',b-7);
 return s.x+128*z;
}
// A closed length-t bridge to z itself, checked at d=t+b column bits.
long long test(const gap& g,U x,int t,int b){
 string w=g.u.substr(0,1);
 for(int j=0;j<t;j++)w=R(w,(x>>j)&1);
 U v=(x>>t)&mask(b),want=x&mask(b);
 for(char c:w){
   if(c==g.u[0]&&v==want)return 1;
   if(b<=T)v=G[v][c-'1']&mask(b);else v=step<false>(v,c-'1',b);
 }
 return 0;
}
struct Stat{int d=0;size_t branches=0;long long hits=0;};
string scan(const gap&g,int limit,int maxd){
 vector<U> v={0};
 int t=1,d=0;
 stringstream st;
 // When the gap still survives, increase t whenever its bridge is impossible
 // at the current precision. All lower t were already excluded.
 while(d<maxd&&t<=limit&&!v.empty()){
  d++;
  vector<U> next;
  vector<U> keep;
  U masklo=mask(max(0,d-3));
  for(U x:v) if(x<=masklo){
    bool f=fixed(g.u,x,d);
    if(d<=12)assert(f==fixed(g.u,x+(1ull<<(d-1)),d));
    if(f)keep.push_back(x);
  }
  for(U j=0;j<(1ULL<<d);j+=masklo+1)for(U x:keep)next.push_back(j+x);
  v.swap(next);
  if(v.empty())continue;
  if(d==1)st<<"gap "<<g.u<<" placements "<<g.s.size()<<"\n";
  while(t<=limit&&t+1<=d){
    int b=min(T,d-t);
    // Try a free extension by up to 3 bits if the table runs out
    // only when the preceding test has any hits.
    long long hits=0;
    for(U x:v)if((hits=test(g,x,t,b)))break;
    if(hits&&b<d-t){
       b=d-t;hits=0;
       for(U x:v)if((hits=test(g,x,t,b)))break;
    }
    if(hits)break;
    st<<" pass t="<<t<<" d="<<d<<" b="<<b<<" rays="<<v.size()<<"\n";
    t++;
  }
 }
 st<<"RESULT "<<g.u<<" d="<<d<<" rays="<<v.size()<<" firstUntested="<<(v.empty()?-1:t)<<"\n";
 return st.str();
}
int main(int argc,char**argv){
 int t=atoi(argv[1]),d=atoi(argv[2]);assert(t>=0&&t<40&&d>=34&&d<63);
 init();auto v=gaps();vector<string> logs(v.size());
 #pragma omp parallel for schedule(dynamic)
 for(int j=0;j<(int)v.size();j++){
  logs[j]=scan(v[j],t,d);
  if(logs[j].find("rays=0 firstUntested=-1")==string::npos){
   #pragma omp critical
   cerr<<logs[j].substr(logs[j].rfind("RESULT"))<<flush;
  }
 }
 cout<<"max t="<<t<<" cap d="<<d<<" gaps="<<v.size()<<"\n";
 for(auto &s:logs)cout<<s;
}
