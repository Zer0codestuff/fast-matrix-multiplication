#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using K=uint64_t;
struct C{int n=0;array<int,5>v{};K key=0;};
C build(vector<int> T){
 sort(T.begin(),T.end());C a;a.n=T.size();assert(a.n<=5);
 for(int j=0;j<a.n;j++){a.v[j]=T[j];a.key|=K(T[j]+1)<<(9*j);}
 return a;
}
vector<C> arc[313][3];
bool subset(const C&a,const C&b){
 if(a.n>b.n)return false;
 int j=0;for(int i=0;i<a.n;i++){while(j<b.n&&b.v[j]<a.v[i])j++;if(j==b.n||b.v[j]!=a.v[i])return false;}
 return true;
}
bool unite(const C&a,const C&b,C&c,int h){
 c=C{};int i=0,j=0;
 while(i<a.n||j<b.n){
  if(c.n>=h)return false;
  int v;
  if(j==b.n||(i<a.n&&a.v[i]<b.v[j]))v=a.v[i++];
  else if(i==a.n||b.v[j]<a.v[i])v=b.v[j++];
  else v=a.v[i++],j++;
  c.v[c.n]=v;c.key|=K(v+1)<<(9*c.n++);
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=7)return 2;
 int h=atoi(argv[1]);int secs=atoi(argv[2]);
 vector<int>H;
 ifstream x(argv[3]);int n,d,p;x>>n>>d>>p;for(int i=0,j;i<n;i++)x>>j,H.push_back(j);sort(H.begin(),H.end());
 for(int a=0;a<3;a++){
  ifstream f(argv[4+a]);string s;bool ok=false;
  unordered_set<K>L;
  while(getline(f,s)){
   if(s.rfind("FINAL complete",0)==0&&s.find("roots 0 299 of 299")!=string::npos)ok=true;
   if(s.rfind("circuit ",0)!=0)continue;
   istringstream g(s);g>>s;vector<int>A;for(int j;g>>j;)A.push_back(j);
   if(A.size()>h)continue;
   C z=build(A);
   if(L.insert(z.key).second){for(int j:A)arc[j][a].push_back(z);}
  }
  if(!ok){cerr<<"incomplete axis "<<a<<"\n";return 3;}
  cerr<<"axis "<<a<<" circuits "<<L.size()<<"\n";
 }
 auto start=chrono::steady_clock::now();bool end=false;
 unsigned long long visits=0,winners=0;
 int r=0;
 for(;r<299&&!end;r++){
  int root=H[r];unordered_set<K>seen;seen.reserve(4096);
  auto dfs=[&](auto &self,C S)->void{
   if(end||!seen.insert(S.key).second)return;
   if((++visits&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs){end=true;return;}
   vector<C>B;bool solved=true;
   for(int i=0;i<S.n;i++){
    int j=S.v[i],q=0,a0=0;vector<C>V;
    for(int a=0;a<3;a++){
     const auto &G=arc[j][a];bool covered=false;
     for(const C&c:G)if(c.v[0]>=root&&subset(c,S)){covered=true;break;}
     if(covered){q++;continue;}
     if(S.n==h)continue;
     int t=0;
     for(const C&c:G){
      if(c.v[0]<root)continue;
      C U;
      if(unite(S,c,U,h)){V.push_back(U);t++;}
     }
     if(t)a0++;
    }
    if(q>=2)continue;
    if(q+a0<2)return;
    if(solved||V.size()<B.size()){B=std::move(V);solved=false;}
   }
   if(solved){
    if(S.n==h){winners++;cout<<"candidate";for(int i=0;i<h;i++)cout<<" "<<S.v[i];cout<<"\n";return;}
    for(int j=r+1;j<299;j++){
     C A;A.n=1;A.v[0]=H[j];C U;
     if(!subset(A,S)&&unite(S,A,U,h))self(self,U);
    }
   }else{
    for(C U:B)self(self,U);
   }
  };
  C S=build({root});dfs(dfs,S);
 }
 cout<<"FINAL "<<(end?"partial":"complete")<<" h "<<h<<" roots "<<(end?r-1:r)<<" visits "<<visits<<" candidates "<<winners<<"\n";
}
