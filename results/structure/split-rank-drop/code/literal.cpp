// Exhaustive two-return ranks, independently generated from the prefix.
// c++ -std=c++17 -O3 literal.cpp -o literal && ./literal
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
void scan(const string &w){
    const int n=w.size(), inf=n+1;
    vector<int> ones(n+1), end(n+1,inf), common(n+1);
    for(int i=0;i<n;i++){
        ones[i+1]=ones[i]+(w[i]=='1');
        int j=i+1;
        while(j<n && w[j]==w[i]) ++j;
        end[i]=j+1;
    }
    for(int s=0;end[0]<=n;s++){
        vector<int> next(n+1,inf);
        array<int,4> best{inf,inf,inf,inf};
        array<long long,4> count{};
        array<array<int,3>,4> witness{};
        fill(common.begin(),common.end(),0);
        for(int i=n-1;i>=0;--i){
            int len=end[i]-i;
            for(int j=i+1;j<n;++j){
                // common[j+1] still belongs to i+1.
                common[j]=(w[i]==w[j]?1+common[j+1]:0);
                if(common[j]<len) continue;
                int a=ones[j]-ones[i], d=(a%2)+2*((j-i-a)%2);
                if(j+len<best[d]) witness[d]={i,j,len};
                ++count[d];
                best[d]=min(best[d],j+len);
            }
            array<int,3> b{best[1],best[2],best[3]};
            sort(b.begin(),b.end());
            next[i]=b[1];
        }
        cout<<"  "<<s<<" "<<end[0];
        for(auto x:count) cout<<" "<<x;
        for(int d=1;d<4;d++) if(count[d]){
            auto [i,j,len]=witness[d];
            cout<<"  d"<<d<<"("<<i<<","<<j<<","<<len<<")";
        }
        cout<<"\n";
        end.swap(next);
    }
}
int main(){
    string k="122";
    for(int i=2;i<40000;++i) k.append(k.at(i)-'0',char('1'+i%2));
    vector<int> p{0};
    for(char c:k) p.push_back(p.back()+c-'0');
    int prev=2;
    for(int r=1;r<=24;++r){
        int a=p.at(prev), b=p.at(a);
        if(r>=21){
            cout<<r<<" "<<a<<" "<<b<<endl;
            scan(k.substr(a,b-a));
            cout<<"pair "<<r<<" "<<prev<<" "<<b<<endl;
            scan(k.substr(prev,b-prev));
        }
        prev=a;
    }
}
