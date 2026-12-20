#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <set>
using namespace std;
using U=uint32_t;
U pm(U a,U b){U x=0;for(int i=0;i<4;i++)if(a>>i&1)x|=b<<(5*i);return x;}
struct S{
 array<U,20>E{};int n=0;
 bool add(U a){while(a){int i=31-__builtin_clz(a);if(E[i])a^=E[i];else{E[i]=a;n++;return true;}}return false;}
};
using P=array<U,2>;
int main(){
 int id,da,db,s,ni,no;
 uint64_t tot=0,opp=0,go=0;
 array<uint64_t,3>co{},pass{};
 map<array<int,4>,uint64_t>H;
 map<array<int,2>,uint64_t>Z;
 while(cin>>id>>da>>db>>s>>ni>>no){
  vector<P>I(ni),O(no);
  for(auto &t:I)cin>>t[0]>>t[1];
  for(auto &t:O)cin>>t[0]>>t[1];
  S K;for(auto [a,b]:I)K.add(pm(a,b));
  assert(K.n==4);
  bool ok=false;
  for(P Q:O)for(P second:O){
   U g=Q[0],b1=Q[1],u=second[0],d=second[1];
   if(Q==second)continue;
   ++tot;
   for(U b0=1;b0<32;b0++)if(b0!=b1){
    P first{g,b0};
    vector<vector<P>>V;
    if(d==b0&&g!=u){
     V.push_back({first});
     for(U b=1;b<32;b++)if(b!=b0)V.push_back({first,{g,b}});
     for(U a=1;a<16;a++)if(a!=g)V.push_back({first,{a,b0}});
    }
    if(d!=b0&&g!=u)V.push_back({first,{g,d}});
    if(d==b0)for(U a=1;a<16;a++)if(a!=g&&a!=u)V.push_back({first,{a,b0}});
    for(auto X:V){
     int typ=X.size()==1?0:X[0][0]==X[1][0]?1:2;
     S K0=K;
     if(X.size()==2&&!K0.add(pm(X[0][0],X[0][1])^pm(X[1][0],X[1][1])))continue;
     auto F=K0;U T=pm(g,b0^b1);if(!F.add(T))continue;
     co[typ]++;
     int n=0;
     for(auto [a,b]:X)for(auto [u,v]:O)if(a!=u&&b!=v){
      U C=pm(a^u,b^v),Z0=pm(a,v)^pm(g,b1);
      auto E=K0;if(!E.add(C))continue;
      auto G=F;G.add(C);
      if(!G.add(Z0))continue;
      ++n;
     }
     if(n){++pass[typ];++H[{da,db,typ,n}];ok=true;}
    }
   }
  }
  if(ok){++go;++Z[{da,db}];}
 }
 cout<<"big-ghost-opposite ordered pairs "<<tot<<" distinct hyperplane charts admitting correcting edges "<<go<<endl;
 for(int i=0;i<3;i++)cout<<"small coset type "<<i<<" checks "<<co[i]<<" pass "<<pass[i]<<endl;
 for(auto [k,v]:Z)cout<<"big support "<<k[0]<<' '<<k[1]<<" distinct kernel charts "<<v<<endl;
 for(auto [k,v]:H)cout<<"geometry "<<k[0]<<' '<<k[1]<<" smalltype "<<k[2]<<" highs "<<k[3]<<" candidate count "<<v<<endl;
}
