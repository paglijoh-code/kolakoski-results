// Independent rerun: c++ -std=c++17 -O3 direct92.cpp -o direct92 && ./direct92
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
static bool smooth(const string& w){
 char a[2700],b[2700];
 const char *p=w.data();int n=w.size();
 while(n){
  char *q=p==a?b:a;
  int k=0;
  for(int i=0;i<n;){
   int j=i+1;
   while(j<n&&p[i]==p[j])j++;
   if(j-i>2)return false;
   if(j-i==2||(i>0&&j<n))q[k++]='0'+j-i;
   i=j;
  }
  assert(k<n);
  p=q;n=k;
 }
 return true;
}
int main(){
 for(auto d:{9,27}){
  int m=d==9?86:97;
  int target=(m-1)*d+1;
  vector<string> row={""},ans;
  uint64_t count=1;int len=0;
  while(!row.empty()){
   if(len==target)ans=row;
   assert(len<=m*d);
   vector<string> next;
   for(string& w:row){
    for(char c='1';c<=(len%d?'2':'1');++c){
     w+=c;if(smooth(w))next.push_back(w);w.pop_back();
    }
   }
   count+=next.size();row.swap(next);++len;
  }
  cout<<"d "<<d<<" words "<<ans.size()<<" nodes "<<count<<" depth "<<len-1<<endl;
  assert(ans.size()==2);
  string rev=ans[0];reverse(rev.begin(),rev.end());
  cout<<"reversal "<<(rev==ans[1])<<" palindromes "<<(rev==ans[0])<<endl;
  for(auto& w:ans)cout<<w<<endl;
 }
}
