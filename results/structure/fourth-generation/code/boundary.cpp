// Direct certificate check. All words and colour strings are in reading order.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
using std::string;
using std::cout;

char flip(char c) {return c=='1'?'2':'1';}
string expand(const string& w, char c) {
    string v;
    v.reserve(2*w.size());
    for(char r:w){
        assert(r=='1'||r=='2');
        v.append(r-'0',c);
        c=flip(c);
    }
    return v;
}
// 1,2 mean colours 1,2. 3,4 mean the same with the first letter deleted.
char colour(char d) {return d>'2'?d-2:d;}
string image(const string& u, string w) {
    for(auto i=u.rbegin();i!=u.rend();++i){
        if(*i>'2'&&w.front()!='2')return "";
        w=expand(w,colour(*i));
        if(*i>'2')w.erase(0,1);
    }
    return w;
}
int height(const string& w) {
    return 2*int(std::count(w.begin(),w.end(),'2'))-int(w.size());
}
bool ok(const string& w, bool top) {
    int h=0;
    for(size_t i=0;i<w.size();++i) {
        h+=w[i]=='2'?1:-1;
        if(top?h<=0:(i>=3&&h>0))return false;
    }
    return true;
}
// A negative answer requires both branches to terminate in a violation.
int dead(const string& u, const string& w, int& maxdepth) {
    if(!w.empty()){
        auto t=image(u,w);
        if(t.empty()||!ok(t,true)||!ok(image("1111",t),false))return 0;
        maxdepth=std::max(maxdepth,int(w.size()));
        assert(w.size()<100); // reaching this cutoff would FAIL the test
    }
    int left=dead(u,w+"1",maxdepth);
    int right=dead(u,w+"2",maxdepth);
    return int(!w.empty())+left+right;
}
struct Proof{string a,b;int dx,dy;};
string live(const string& u, Proof p) {
    assert(p.a.size()==10 && !p.b.empty());
    auto lift=[&](char d){
        char c=colour(d);
        if(d>'2')assert(p.a.front()=='2');
        assert(p.b.size()%2==0);
        p.b=expand(p.b,p.a.size()%2?flip(c):c);
        p.a=expand(p.a,c);
        if(d>'2')p.a.erase(0,1);
    };
    for(auto i=u.rbegin();i!=u.rend();++i)lift(*i);
    assert(height(p.b)==p.dx&&p.dx>=0&&ok(p.a+p.b,true));
    string start=(p.a+p.b).substr(0,7);
    for(int j=0;j<4;++j)lift('1');
    assert(-height(p.b)==p.dy&&p.dy>=0&&ok(p.a+p.b,false));
    return start;
}
string common(const std::set<string>& S) {
    string s=*S.begin();
    for(const auto& t:S)while(t.compare(0,s.size(),s)!=0)s.pop_back();
    return s;
}
string forced(string u) {
    string s;
    if(u.back()>'2')s="2";
    for(auto i=u.rbegin();i!=u.rend();++i){
        if(*i>'2'&&s.front()!='2')return "";
        s=expand(s+"1",colour(*i));
        if(*i>'2')s.erase(0,1);
    }
    return s;
}
string kolakoski(int n) {
    string w="122";
    w.reserve(n+2);
    for(int j=2;int(w.size())<n;++j)w.append(w[j]-'0',j%2?'2':'1');
    w.resize(n);return w;
}
void verify(bool marked){
    std::ifstream in(marked?"certificates/marked.txt":"certificates/loops.txt");
    std::map<string,Proof> data;
    string u; Proof p;
    while(in>>u>>p.a>>p.b>>p.dx>>p.dy)assert(data.emplace(u,p).second);
    assert(in.eof());
    std::set<string> current{""};
    int checked=0, maxnodes=0, maxdepth=0, discarded=0;
    cout<<"depth live dead common-colours\n";
    for(int k=1;k<=(marked?14:26);++k){
        std::set<string> next,starts;
        for(const auto& t:current)for(char c:string(marked?"1234":"12")){
            u=t+c;
            if(data.count(u)){
                starts.insert(live(u,data.at(u)));++checked;next.insert(u);
            }else{
                maxnodes=std::max(maxnodes,dead(u,"",maxdepth));++discarded;
            }
        }
        assert(!next.empty());
        cout<<k<<" "<<next.size()<<" "<<(marked?4:2)*current.size()-next.size()<<" "<<common(next)<<std::endl;
        if(marked&&k==11){
            string s="2421112134";
            assert(current.count(s));
            string x=forced(s);
            assert(x.size()==119);
            size_t longest=0;
            for(const auto& t:next){
                auto w=forced(t);
                size_t i=0;
                while(i<std::min(w.size(),x.size())&&w[i]==x[i])++i;
                assert(i<std::min(w.size(),x.size()));
                longest=std::max(longest,i);
            }
            cout<<"incompatible "<<s<<" length "<<x.size()<<" longest agreement "<<longest<<"\n";
        }
        if(marked&&k==14){
            assert(starts==std::set<string>({"2212211","2212212"}));
            cout<<"both seventh letters at depth 14\n";
        }
        current.swap(next);
    }
    assert(checked==int(data.size()));
    cout<<"loops "<<checked<<" rejected "<<discarded<<" max-nodes "<<maxnodes
        <<" max-depth "<<maxdepth<<"\n";
    if(marked)return;
    assert(common(current)=="22122112222221111");
    string s=forced(common(current));
    assert(s.size()==1636);
    string z;std::ifstream("certificates/prefix.txt")>>z;
    assert(z==s);
    cout<<"common prefix "<<s.size()<<"\n";
    auto K=kolakoski(60000000);
    string swap=s;
    for(char& c:swap)c=flip(c);
    assert(K.find(s.substr(0,1434))==string::npos);
    assert(K.find(swap.substr(0,1434))==40967910);
    size_t lcp=0;
    while(lcp<s.size()&&K[40967910+lcp]==swap[lcp])++lcp;
    cout<<"first swapped 1434 at site 40967911; agreement through "<<lcp<<" of 1636\n";
    cout<<"unswapped 1434 absent within 60000000 letters\n";
}

// For seven particular survivors, check the parent and ALL four children.
// This includes strings differing only in whether their eighth run is cut.
void extensions() {
    std::ifstream in("certificates/children.txt");
    std::map<string,Proof> data;
    string u; Proof p;
    while(in>>u>>p.a>>p.b>>p.dx>>p.dy)assert(data.emplace(u,p).second);
    assert(in.eof());
    int used=0;
    cout<<"parent children rejected-nodes maximal-rejected-depth\n";
    for(const auto& [s,pr]:data)if(s.size()==20){
        live(s,pr);
        ++used;
        int height=0,nodes=0;
        string digits;
        for(char c:string("1234")){
            auto it=data.find(s+c);
            if(it!=data.end()){
                live(it->first,it->second);
                ++used;
                digits+=c;
            }else{
                nodes+=dead(s+c,"",height);
            }
        }
        cout<<s<<" "<<(digits.empty()?"-":digits)<<" "<<nodes<<" "<<height<<"\n";
    }
    assert(used==13&&data.size()==13);
    string pfx="221221122222211342";
    auto w=forced(pfx+"32");
    assert(w.size()==4642&&w==forced(pfx+"11"));
    cout<<"identical prefixes "<<w.size()<<" lower "<<image("1111",w).size()<<"\n";
}

// Compare all the blocks of two pairs in the counterexample to greed.
void greedy(){
    string u="221221122222211111212122";
    std::ifstream in("certificates/loops.txt");
    std::map<string,Proof> loops;
    string s; Proof p;
    while(in>>s>>p.a>>p.b>>p.dx>>p.dy)loops.emplace(s,p);
    assert(in.eof());
    live(u,loops.at(u));
    live(u+"21",loops.at(u+"21"));
    live(u+"22",loops.at(u+"22"));
    int maxval=-1;
    string winner;
    cout<<"two-step choice top margin lower margin product\n";
    for(char a:string("1234"))for(char b:string("1234")){
        string c=string(1,a)+b;
        auto t=forced(u+c);
        if(t.empty()||!ok(t,true))continue;
        auto v=image("1111",t);
        if(!ok(v,false))continue;
        int x=height(t),y=1-height(v);
        cout<<c<<" "<<x<<" "<<y<<" "<<x*y<<"\n";
        if(x*y>maxval){
            maxval=x*y; winner=c;
        }
    }
    assert(winner=="24");
    int md=0;
    auto nodes=dead(u+winner,"",md);
    cout<<"greedy "<<winner<<" rejected-nodes "<<nodes<<" maximal-depth "<<md<<"\n";
}

int main(){verify(false);verify(true);extensions();greedy();}
