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
   long cnt=0,critical=0,checked=0,wins=0,threewin=0,boxwin=0;int one=0,mx=0;
   long onecrit=0,oneports=0,onewin=0;
   for(V x:L){
     Solve W,K=S;auto T=nil;for(V a:look[x])T.push_back(a);
     for(V a:T){W.add(a);K.add(a);}one=max(one,W.n);
     if(W.n!=7)continue;
     ++onecrit;if(K.n!=10)return 6;
     for(V a:T){
       ++oneports;auto [u,v]=uv[a];Solve P,Q;
       for(int r=0;r<7;++r){V g=dyad(1<<r,v);P.add(K.drop(g));Q.add(W.drop(g));}
       for(int r=0;r<5;++r){V g=dyad(u,1<<r);P.add(K.drop(g));Q.add(W.drop(g));}
       if(Q.n-P.n>=3)++onewin;
     }
   }
   if(one>=9)return 3; // needed by the two-pole proof for a 1D quotient.
   for(auto a=L.begin();a!=L.end();++a)for(auto b=a+1;b!=L.end();++b){
      V x=*a,y=*b,z=x^y;
      if(look.count(z)&&z<y)continue;
      ++cnt;
      if(nil.size()+occ(x)+occ(y)+occ(z)<8)continue;
      vector<V> T=nil;for(V t:{x,y,z}){auto d=look.find(t);if(d!=look.end())T.insert(T.end(),d->second.begin(),d->second.end());}
      Solve W,K=S;
      for(V w:T){K.add(w);W.add(w);}
      if(K.n!=11)return 4;
      mx=max(mx,W.n);
      if(W.n<8)continue;
      if(W.n>9)return 5;
      ++critical;
      // Image of a linear port in K/W, computed as graph elimination.
      auto port=[&](const vector<V>& G){
         array<V,35> xx{},yy{};Solve Out;
         for(V g:G){
            V t=K.drop(g),s=W.drop(g);
            while(t){
               int k=63-__builtin_clzll(t);
               if(!xx[k]){xx[k]=t;yy[k]=s;break;}
               t^=xx[k];s^=yy[k];
            }
            if(!t)Out.add(s);
         }
         return Out;
      };
      Solve allsingle;
      bool three=false, box=false;
      for(V w:T){
         vector<V> G;auto [a0,b0]=uv[w];
         for(int r=0;r<7;++r)G.push_back(dyad(1<<r,b0));
         for(int r=0;r<5;++r)G.push_back(dyad(a0,1<<r));
         Solve P=port(G);++checked;
         if(P.n>=11-W.n)three=true;
         for(V a:P.a)if(a)allsingle.add(a);
      }
      if(W.n==9) {
         if(allsingle.n>=2)++wins;
         for(auto i0=T.begin();i0!=T.end();++i0)for(auto j0=i0+1;j0!=T.end();++j0){
            auto [u1,v1]=uv[*i0];auto [u2,v2]=uv[*j0];
            if(u1!=u2&&v1!=v2)continue;
            vector<V> G;
            if(u1==u2) {
               for(int i=0;i<7;++i){G.push_back(dyad(1<<i,v1));G.push_back(dyad(1<<i,v2));}
               for(int i=0;i<5;++i)G.push_back(dyad(u1,1<<i));
            } else {
               for(int i=0;i<5;++i){G.push_back(dyad(u1,1<<i));G.push_back(dyad(u2,1<<i));}
               for(int i=0;i<7;++i)G.push_back(dyad(1<<i,v1));
            }
            if(port(G).n>=2)box=true;
         }
      }
      if(three)++threewin;
      if(box)++boxwin;
   }
   cout<<i<<" "<<j<<" "<<nil.size()<<" "<<L.size()<<" "<<one<<" "<<cnt<<" "<<mx<<" "<<critical<<" "<<checked<<" "<<wins<<" "<<threewin<<" "<<boxwin<<" "<<onecrit<<" "<<oneports<<" "<<onewin<<endl;
 }
}
