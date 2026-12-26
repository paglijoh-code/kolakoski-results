#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

struct Edge {
    int next, len, sum, sign;
};
using Row = array<Edge, 2>;
vector<Row> tab;
struct Node { int child[2] = {-1,-1}; };
vector<Node> trie;
int cap = 128, ppm = 2000, longest = 0;
long long live = 0, peak = 0;

bool smooth(string s) {
    while (!s.empty()) {
        string d;
        for (size_t i=0, j; i<s.size(); i=j) {
            j=i+1;
            while (j<s.size() && s[j]==s[i]) ++j;
            if (j-i>2) return false;
            if (j-i==2 || (i && j<s.size())) d += char('0'+j-i);
        }
        s=d;
    }
    return true;
}

int build(string s) {
    int id=trie.size();
    trie.emplace_back();
    if (int(s.size())<cap) for (int a=0;a<2;++a) {
        string w=s+char('1'+a);
        if (smooth(w)) {
            int k=build(w);
            trie[id].child[a]=k;
        }
    }
    return id;
}

bool visit(int state, int id, int phase, long long excess, int depth) {
    for (int a=0;a<2;++a) {
        int k=trie[id].child[a];
        if (k<0) continue;
        const Edge &e=tab[state][a];
        long long x=excess+1000000LL*phase*e.sum-1LL*ppm*e.len;
        if (x<=0) continue;
        ++live;
        peak=max(peak,x);
        longest=max(longest,depth+1);
        if (depth+1==cap || !visit(e.next,k,phase*e.sign,x,depth+1)) return false;
    }
    return true;
}


int certify(int base,int height) {
    live=peak=longest=0;
    for (int h=base+1;h<=height;++h) {
        vector<Row> next(1<<h);
        for (int s=0;s<(1<<h);++s) {
            int c=s&1;
            Edge x=tab[s>>1][c], y=tab[x.next][c];
            next[s][0]={2*x.next+1-c,x.len,x.sum,x.sign};
            next[s][1]={2*y.next+1-c,x.len+y.len,x.sum+x.sign*y.sum,x.sign*y.sign};
        }
        tab.swap(next);
    }
    for (int s=0;s<(1<<height);++s) for (int phase : {1,-1}) {
        if (!(visit(s,0,phase,0,0))) {
            cout<<"inconclusive at state "<<s<<" sign "<<phase<<" cap "<<cap<<endl;
            return 1;
        }
    }
    cout<<"certified depth "<<height<<" ppm "<<ppm<<" trie "<<trie.size()
        <<" live "<<live<<" longest "<<longest<<" peak "<<peak<<endl;
    return 0;
}

int main(int argc, char** argv) {
    if(argc!=2 || (string(argv[1])!="1" && string(argv[1])!="2")) return 2;
    int length=atoi(argv[1]);
    build("");
    tab.resize(2);
    for (int c=0;c<2;++c) for (int a=0;a<2;++a)
        tab[c][a]={1-c,1+a,int(!c && 1+a==length),c && !a ? -1 : 1};
    cout<<"run length "<<length<<" ";
    return certify(1,22);
}
