// In-place version of the omission-markers rank algorithm. One prefix, all rows.
// c++ -std=c++17 -O3 rows.cpp -o rows && ./rows
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <string_view>
#include <vector>
using namespace std;
int main(){
    constexpr int R=41;
    vector<int> cut{2,3};
    string w="122";
    int label=1;
    for(int r=1;r<=R;r++){
        for(int i=cut[r-1];i<cut[r];++i){
            int count=w.at(i)-'0';
            w.append(count,char('1'+i%2));
            if(count==1) label^=1+i%2;
        }
        cut.push_back(int(w.size()));
    }
    const int n=w.size(), inf=n+1;
    vector<int> e(n+1,inf);
    for(int i=n-2;i>=0;--i) e[i]=w[i]!=w[i+1]?i+2:e[i+1];
    vector<int> single(R+1,-1), adjacent(R+1,-1);
    for(int s=0;e[0]<=n;s++){
        for(int r=0;r<=R;r++){
            if(e[cut[r]]<=cut[r+1]) single[r]=s;
            if(r && e[cut[r-1]]<=cut[r+1]) adjacent[r]=s;
        }
        map<string_view,array<int,4>> starts;
        int last[4]={inf,inf,inf,inf};
        int right=inf, a=label;
        for(int i=n-1;i>=0;--i){
            a^=w[i]-'0';
            if(e[i]<right){
                int len=e[i]-i;
                auto &q=starts[string_view(w.data()+i,len)];
                for(int d=1;d<4;++d) if(int j=q[a^d])
                    last[d]=min(last[d],j+len);
                q[a]=i;
            }
            right=e[i];
            e[i]=min({max(last[1],last[2]),max(last[2],last[3]),max(last[1],last[3])});
        }
        assert(a==0);
    }
    cout<<"r left right single adjacent\n";
    for(int r=0;r<=R;r++)
        cout<<r<<" "<<cut[r]<<" "<<cut[r+1]<<" "<<single[r]<<" "<<(r?to_string(adjacent[r]):"-")<<"\n";
}
