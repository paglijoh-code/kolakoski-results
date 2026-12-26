// c++ -O3 -std=c++17 simple.cpp -o simple && ./simple
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr int H=438; // maximum list width proved in the note
using Costs=array<unsigned char,H+1>;
struct Spans { vector<int> cost[3]; };
Spans spans[334];
void test(int N){
    vector<int> k{0,1,2,2};
    for(int a=2;int(k.size())<=N;){
        int b=k.size()-1;
        for(int i=a+1;i<=b;i++) for(int j=0;j<k[i];j++) k.push_back(2-i%2);
        a=b;
    }
    assert(k.size()>size_t(N));
    int run=0;
    for(int i=1;run<N;i++)
        for(int j=0;j<k.at(i) && run<N;j++)
            if(k.at(++run)!=2-i%2) throw "invalid K";
    vector<int> p(N+1);
    for(int i=1;i<=N;i++) p[i]=p[i-1]+k[i];
    vector<Costs> f(N+1);
    // f[a][width] is minimum cost, saturated at 3.
    for(int a=N;a>=7;a--){
        Costs &v=f[a];
        v.fill(3);
        // Suffix lists are used at distances 5..332 only.
        auto &row=spans[a%334];
        for(auto &t:row.cost) t.clear();
        int q=0;
        for(int b=a+1;b<=min(a+330,N);b++){
            if(b-a<=5) q=q*10+k[b];
            int g=b-a;
            if(g<4) continue;
            int x=p[a]+1,y=p[b]-1,h=y-x;
            assert(x>a && h>=0);
            int c=3;
            if(y>N) c=1;
            else if(h<=H) c=max(1,(int)f[x][h]);
            if(g>176) c=max(c,2);
            if(((g==4 && (q==1221 || q==(a%2?1122:2211))) ||
                (g==5 && a%2 && q==11211)) && (y>N || f[x][h]==0)){
                // h<=8 here, so two gaps and a root cannot fit.
                c=0;
            }
            if(c>2) continue;
            v[g]=min((int)v[g],c);
            for(int z=b+1;z<=min(N-4,b+2);z++){
                if(k[z-1]==k[b+2]) continue;
                for(int t=0;t<=2-c;t++)
                    for(int width:spans[z%334].cost[t]){
                        int len=z-a+width;
                        if(len>H) break;
                        v[len]=min((int)v[len],c+t);
                    }
            }
        }
        for(int j=4;j<=H;j++) if(v[j]<3) row.cost[v[j]].push_back(j);
    }
    int total=0;
    cout<<N;
    for(int a=6;a<=1325;a++) for(int b=a+1;b<=a+2;b++){
        if(k[b-1]==k[a+2]) continue;
        int h=p[a]-1-b;
        assert(b+H<=N);
        if(h>=4 && h<=H && f[b][h]<3){
            cout<<" ("<<a<<","<<b<<"] cost "<<int(f[b][h]);
            ++total;
        }
    }
    cout<<" count "<<total<<endl;
}
int main(){
    test(262144);
    test(524288);
}
