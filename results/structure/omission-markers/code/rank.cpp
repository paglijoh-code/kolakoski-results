// Two-return rank of factors of the rows of the Kolakoski sequence (NOTE.md, section 6).
// Builds the rows I_r of K (cut coordinates, row 0 = the single letter 2) and, for the rows
// r = 15, 20, 24, 28, 32, 36, 40, 45, prints: r, the row length, then the minimum length of a
// factor of the row having rank >= 0, 1, 2, ... as long as one exists.
// A slice w[i:j) has rank >= s+1 if it contains two pairs of equal rank->=s factors whose return
// vectors (#1, #2 mod 2 of the word between the two starts) are independent over F_2.
// Only inclusion-minimal qualifying slices need to be stored; on row 15 the result is also checked
// against an exhaustive scan over all pairs. Build: g++ -O3 -std=c++17 rank.cpp -o rank
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <string_view>
#include <vector>
using namespace std;
void ranks(int r,const string& w){
    int n=w.size(),inf=n+1;
    vector<int> a(n+1),e(n+1,inf),f(n+1,inf);
    for(int i=0;i<n;++i) a[i+1]=a[i]^int(w[i]);
    for(int i=n-2;i>=0;--i) e[i]=w[i]!=w[i+1]?i+2:e[i+1];
    cout<<r<<" "<<n;
    while(e[0]<=n){
        map<string_view,array<int,4>> next;
        int last[4]={inf,inf,inf,inf},mn=inf;
        for(int i=n-1;i>=0;--i){
            if(e[i]<e[i+1]){
                int l=e[i]-i;
                mn=min(mn,l);
                auto &q=next[string_view(w.data()+i,l)];
                for(int d=1;d<4;++d) if(int j=q[a[i]^d])
                    last[d]=min(last[d],j+l);
                q[a[i]]=i; // 0 is safe, as a stored start is always strictly later
            }
            f[i]=min({max(last[1],last[2]),max(last[2],last[3]),max(last[1],last[3])});
        }
        // Exhaust all pairs, without the minimal-word shortcut, on the small row.
        if(r==15){
            int dlim[4]={inf,inf,inf,inf};
            for(int i=n-1;i>=0;--i){
                if(e[i]<=n) for(int j=i+1;j+e[i]-i<=n;j++){
                    int d=a[i]^a[j], l=e[i]-i;
                    if(d && w.compare(i,l,w,j,l)==0) dlim[d]=min(dlim[d],j+l);
                }
                assert(f[i]==min({max(dlim[1],dlim[2]),max(dlim[2],dlim[3]),max(dlim[1],dlim[3])}));
            }
        }
        cout<<" "<<mn;
        e.swap(f);
    }
    cout<<endl;
}
int main(){
    int u=2;
    string w(1,2);
    for(int r=0;r<=45;++r){
        if(r==15||r==20||r==24||r==28||r==32||r==36||r==40||r==45) ranks(r,w);
        if(r==45) break;
        string v;
        for(int c:w){v.append(c,char(1+(u&1))); ++u;}
        w.swap(v);
    }
}
