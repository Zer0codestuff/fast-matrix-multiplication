#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using V=uint64_t;
struct Solve{
 array<V,35> a{};
 int n=0;
 V drop(V x)const{
   for(int k=34;k>=0;--k)if((x>>k)&1&&a[k])x^=a[k];
   return x;
 }
 void add(V x){x=drop(x);if(x){a[63-__builtin_clzll(x)]=x;++n;}}
};
V dyad(int a,int b) {
 V x=0;
 for(int i=0;i<7;++i)if((a>>i)&1)x|=V(b)<<(5*i);
 return x;
}
int main(){
 vector<V> DD;unordered_map<V,pair<int,int>> uv;
 for(int a=1;a<128;++a)for(int b=1;b<32;++b){V x=dyad(a,b);DD.push_back(x);uv[x]={a,b};}
 int i,j,n;
 while(cin>>i>>j>>n){
   Solve S;while(n--){V x;cin>>x;S.add(x);}
   if(S.n!=9)return 2;
   unordered_map<V,vector<V>> look;look.reserve(4096);
   for(V r:DD)look[S.drop(r)].push_back(r);
   auto nil=look[0];vector<V> L;for(auto& u:look)if(u.first)L.push_back(u.first);
   sort(L.begin(),L.end());auto occ=[&](V x){auto i=look.find(x);return i==look.end()?0:i->second.size();};
   long cnt=0,critical=0,checked=0,wins=0;int one=0,mx=0;
   for(V x:L){Solve W;for(V a:nil)W.add(a);for(V a:look[x])W.add(a);one=max(one,W.n);}
   if(one>=9)return 3; // needed by the two-pole proof for a 1D quotient.
   for(auto a=L.begin();a!=L.end();++a)for(auto b=a+1;b!=L.end();++b){
      V x=*a,y=*b,z=x^y;
      if(look.count(z)&&z<y)continue;
      ++cnt;
      if(nil.size()+occ(x)+occ(y)+occ(z)<10)continue;
      vector<V> T=nil;for(V t:{x,y,z}){auto d=look.find(t);if(d!=look.end())T.insert(T.end(),d->second.begin(),d->second.end());}
      Solve W,K=S;
      for(V w:T){K.add(w);W.add(w);}
      if(K.n!=11)return 4;
      mx=max(mx,W.n);
      if(W.n<10)continue;
      if(W.n>10)return 5; // would be an exact rank-11 formula
      ++critical;
      for(V w:T){
         Solve P,Q;auto [a0,b0]=uv[w];
         for(int r=0;r<7;++r){V g=dyad(1<<r,b0);P.add(K.drop(g));Q.add(W.drop(g));}
         for(int r=0;r<5;++r){V g=dyad(a0,1<<r);P.add(K.drop(g));Q.add(W.drop(g));}
         ++checked;if(Q.n>P.n)++wins;
      }
   }
   cout<<i<<" "<<j<<" "<<nil.size()<<" "<<L.size()<<" "<<one<<" "<<cnt<<" "<<mx<<" "<<critical<<" "<<checked<<" "<<wins<<endl;
 }
}
