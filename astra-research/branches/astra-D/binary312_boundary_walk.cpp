#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <unordered_map>
#include <unordered_set>
#include <queue>
#include <random>
#include <cstring>
using namespace std;
using T=array<uint64_t,3>;
static uint64_t mix(uint64_t a){a^=a>>30;a*=0xbf58476d1ce4e5b9ull;a^=a>>27;a*=0x94d049bb133111ebull;return a^(a>>31);}
uint64_t h(const T& t){return mix(t[0]+37)^mix(t[1]+6017)^mix(t[2]+72917);}
struct S{
 vector<T> p;
 vector<int> used;
 int dep=0;uint64_t seen=0; int bridge=0;int id=0;
};
vector<T>A;
unordered_map<uint64_t,vector<int>> M[3];
int bestBridge=0;
bool absent(const S &s,int k){return binary_search(s.used.begin(),s.used.end(),k);}
int bridge(const S &s){
 int n=0;
 for(auto& q:s.p)for(int a=0;a<3;a++){
   auto r=M[a].find(q[a]);
   if(r!=M[a].end())for(int k:r->second)if(!absent(s,k))n++;
 }
 return n;
}
uint64_t hashS(const S&s){
 uint64_t z=0;
 for(auto t:s.p)z^=h(t);
 for(auto i:s.used)z^=mix(i+1378799);
 return z;
}
unordered_set<uint64_t> visited;
struct order{
 bool operator()(const S&a,const S&b)const{
  return make_tuple(a.dep-a.bridge, -int(a.used.size()),a.id)>make_tuple(b.dep-b.bridge,-int(b.used.size()),b.id);
 }
};
priority_queue<S,vector<S>,order> Q;
int npush=0;
bool fast_decrease(const S& s,int p,int q,const T&t,const T&u,int anc,ostream&f){
 if(t[0]!=0&&t[1]!=0&&t[2]!=0&&u[0]!=0&&u[1]!=0&&u[2]!=0){
  bool b=false;
  for(int n=0;n<3;n++)if(t[(n+1)%3]==u[(n+1)%3]&&t[(n+2)%3]==u[(n+2)%3])b=true;
  if(!b){
   for(int a=0;a<3&&!b;a++){
    for(size_t j=0;j<s.p.size();j++)if((int)j!=p&&int(j)!=q&&
      ((s.p[j][(a+1)%3]==t[(a+1)%3]&&s.p[j][(a+2)%3]==t[(a+2)%3])||
       (s.p[j][(a+1)%3]==u[(a+1)%3]&&s.p[j][(a+2)%3]==u[(a+2)%3]))){b=true;break;}
    if(!b)for(int z=0;z<2&&!b;z++){
     const auto&Z=z?t:u;
     auto r=M[(a+1)%3].find(Z[(a+1)%3]);
     if(r!=M[(a+1)%3].end())for(auto k:r->second)
        if(k!=anc&&!absent(s,k)&&A[k][(a+2)%3]==Z[(a+2)%3]){b=true;break;}
    }
   }
  }
  if(!b)return false;
 }
 f<<s.p.size()<<' '<<s.used.size()<<' '<<p<<' '<<q<<' '<<anc<<"\n";
 for(auto z:s.p)f<<z[0]<<' '<<z[1]<<' '<<z[2]<<"\n";
 for(int i:s.used)f<<i<<' ';f<<"\n";
 f<<t[0]<<' '<<t[1]<<' '<<t[2]<<"\n"<<u[0]<<' '<<u[1]<<' '<<u[2]<<"\n";
 return true;
}
bool change(const S &s,int p,int q,int g,int anc,int maxD,size_t cap,ostream&f){
 const T&A0=s.p[p];const T&B0=anc<0?s.p[q]:A[anc];const int i=(g+1)%3,j=(g+2)%3;
 for(int k=0;k<2;k++){
  T a=A0,b=B0;
  if(k==0){a[i]^=b[i];b[j]^=a[j];}
  else {b[i]^=a[i];a[j]^=b[j];}
  if(fast_decrease(s,p,q,a,b,anc,f))return true;
  if(s.dep>=maxD||visited.size()>=cap)continue;
  const uint64_t z=s.seen^h(A0)^h(a)^h(b)^(anc<0?h(B0):mix(anc+1378799));
  if(!visited.insert(z).second)continue;
  S w=s;w.dep++;w.seen=z;w.p[p]=a;w.id=npush++;
  if(anc<0)w.p[q]=b;
  else{w.p.push_back(b);w.used.insert(lower_bound(w.used.begin(),w.used.end(),anc),anc);}
  w.bridge=bridge(w);Q.push(move(w));
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int maxD=atoi(argv[1]);size_t cap=stoull(argv[2]);ofstream f(argv[3]);
 A.resize(275);
 for(auto&t:A)cin>>t[0]>>t[1]>>t[2];
 for(int j=0;j<275;j++)for(int k=0;k<3;k++)M[k][A[j][k]].push_back(j);
 int n;cin>>n;while(n--){
  S s;cin>>s.dep; s.p.resize(38);
  for(auto&t:s.p)cin>>t[0]>>t[1]>>t[2];
  s.bridge=bridge(s);s.seen=hashS(s);s.id=npush++;
  if(visited.insert(s.seen).second)Q.push(move(s));
 }
 size_t pops=0;int maxanchors=0;
 while(!Q.empty()){
  S s=Q.top();Q.pop();++pops;
  maxanchors=max(int(s.used.size()),maxanchors);bestBridge=max(s.bridge,bestBridge);
  if(pops%10000==0)cerr<<"pops "<<pops<<" queue "<<Q.size()<<" visited "<<visited.size()<<" anchors "<<maxanchors<<" contact "<<bestBridge<<endl;
  for(int i=0;i<int(s.p.size());i++)for(int h=0;h<3;h++){
   for(int j=i+1;j<int(s.p.size());j++)if(s.p[i][h]==s.p[j][h]&&change(s,i,j,h,-1,maxD,cap,f)){cout<<"FOUND "<<pops<<' '<<s.dep<<" anchors "<<s.used.size()<<endl;return 0;}
   auto r=M[h].find(s.p[i][h]);
   if(r!=M[h].end())for(int l:r->second)if(!absent(s,l)&&change(s,i,-1,h,l,maxD,cap,f)){cout<<"FOUND "<<pops<<' '<<s.dep<<" anchors "<<s.used.size()<<endl;return 0;}
  }
 }
 cout<<"no result pops "<<pops<<" visited "<<visited.size()<<" max anchors "<<maxanchors<<" bridge "<<bestBridge<<endl;
}
