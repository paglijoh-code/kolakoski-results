// dnr2.cpp -- exact D_n(R), F_n(R) by direct enumeration of all smooth words of length R.
//   D_n(R) = min over smooth words w of length R and entering n-phases y of the number of distinct phases
//            at the R departure cuts;
//   F_n(R) = max over (w,y) of the number of visits to one phase among the R+1 cuts (both ends counted).
// A word is smooth (C-infinity) if it has no run of length >= 3 and its derivative (drop exterior runs of
// length 1, read the remaining run lengths) is smooth; prefixes of smooth words are smooth, so a DFS finds all.
// Phase action: g_e(b0,u) = (1-b0, g_{1+b0}^e(u)), phases packed with bit 0 = b0.
// Usage: ./dnr2 n R [more R ...]
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
typedef uint32_t U;
static int n; static vector<U> nxt[3];
static void build(){
    vector<U> a[3]; a[1]={0}; a[2]={0};
    for(int k=1;k<=n;k++){ U mk=U(1)<<k; vector<U> b[3];
        for(int e=1;e<=2;e++){ b[e].resize(mk);
            for(U p=0;p<mk;p++){ U b0=p&1,u=p>>1; for(int r=0;r<e;r++) u=a[1+b0][u]; b[e][p]=(1-b0)|(u<<1);} }
        a[1].swap(b[1]); a[2].swap(b[2]); }
    nxt[1]=a[1]; nxt[2]=a[2];
}
static bool smooth(const vector<unsigned char>&w0){
    static thread_local vector<unsigned char> w,runs; w=w0;
    while(!w.empty()){
        runs.clear(); size_t i=0;
        while(i<w.size()){ size_t k=i; while(k<w.size()&&w[k]==w[i]) k++; if(k-i>2) return false; runs.push_back((unsigned char)(k-i)); i=k; }
        size_t a=0,b=runs.size(); if(b>a && runs[a]==1) a++; if(b>a && runs[b-1]==1) b--;
        w.assign(runs.begin()+a,runs.begin()+b);
    }
    return true;
}
static void gen(vector<unsigned char>&w,int R,vector<string>&out){
    if((int)w.size()==R){ out.emplace_back(w.begin(),w.end()); return; }
    for(unsigned char c=1;c<=2;c++){ w.push_back(c); if(smooth(w)) gen(w,R,out); w.pop_back(); }
}
int main(int argc,char**argv){
    n=atoi(argv[1]); build(); U m=U(1)<<n;
    for(int a=2;a<argc;a++){
        int R=atoi(argv[a]); vector<string> W; { vector<unsigned char> w; gen(w,R,W); }
        long bestD=1L<<60,bestF=0; long wD=-1,wF=-1; U yD=0,yF=0;
        #pragma omp parallel
        {
            vector<U> stamp(m,0); vector<unsigned short> mult(m,0); U id=0; long lD=1L<<60,lF=0,lwD=-1,lwF=-1; U lyD=0,lyF=0;
            #pragma omp for schedule(dynamic,8)
            for(long wi=0;wi<(long)W.size();wi++){
                const string&w=W[wi];
                for(U y=0;y<m;y++){
                    if(++id==0){ fill(stamp.begin(),stamp.end(),0); id=1; }
                    U p=y; long D=0,F=0;
                    for(int c=0;c<=R;c++){
                        if(stamp[p]!=id){ stamp[p]=id; mult[p]=1; if(c<R) D++; if(F<1)F=1; }
                        else { unsigned short k=++mult[p]; if(k>F)F=k; }
                        if(c<R) p=nxt[(int)w[c]][p];
                    }
                    // D counts phases first seen at a departure cut; a phase first seen at the final cut c=R is not a
                    // departure cut and is not counted (stamp set but D not incremented).
                    if(D<lD || (D==lD && (wi<lwD || (wi==lwD && y<lyD)))){ lD=D; lwD=wi; lyD=y; }
                    if(F>lF || (F==lF && (wi<lwF || (wi==lwF && y<lyF)))){ lF=F; lwF=wi; lyF=y; }
                }
            }
            #pragma omp critical
            {
                if(lD<bestD || (lD==bestD && (lwD<wD || (lwD==wD && lyD<yD)))){ bestD=lD; wD=lwD; yD=lyD; }
                if(lF>bestF || (lF==bestF && (lwF<wF || (lwF==wF && lyF<yF)))){ bestF=lF; wF=lwF; yF=lyF; }
            }
        }
        auto show=[&](long wi){ string s; for(char c: W[wi]) s.push_back('0'+c); return s; };
        auto bits=[&](U y){ string s; for(int i=0;i<n;i++) s.push_back('0'+((y>>i)&1)); return s; };
        printf("n=%d R=%d smooth_words=%zu D_n(R)=%ld F_n(R)=%ld\n  argminD: w=%s y=%s\n  argmaxF: w=%s y=%s\n",
               n,R,W.size(),bestD,bestF,show(wD).c_str(),bits(yD).c_str(),show(wF).c_str(),bits(yF).c_str());
        fflush(stdout);
    }
    return 0;
}
