#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using V=uint64_t;
struct Solve{
 array<V,35> a{};int n=0;
 V drop(V x)const{
   int k=0;
   while(x>>k){
      k=__builtin_ctzll(x>>k)+k;
      if(a[k])x^=a[k];
      if(++k==35)break;
   }
   return x;
 }
 void add(V x){x=drop(x);if(x){a[__builtin_ctzll(x)]=x;++n;}}
};
V dyad(int a,int b) {
 V x=0;for(int i=0;i<7;++i)if((a>>i)&1)x|=V(b)<<(5*i);
 return x;
}
vector<V> port1(int a,int b){vector<V> G;for(int i=0;i<7;++i)G.push_back(dyad(1<<i,b));for(int i=0;i<5;++i)G.push_back(dyad(a,1<<i));return G;}
Solve image(const Solve&W,const Solve&K,const vector<V>&G){
 array<V,35> x{},y{};Solve Out;
 for(V a:G){
    V t=K.drop(a),s=W.drop(a);
    while(t){
       int k=63-__builtin_clzll(t);
       if(!x[k]){x[k]=t;y[k]=s;break;}
       t^=x[k];s^=y[k];
    }
    if(!t)Out.add(s);
 }
 return Out;
}
int port(const Solve&W,const Solve&K,const vector<V>&G){return image(W,K,G).n;}
using Pair=pair<int,int>;
long T5[6],N5[6];
void test(const Solve&W,const Solve&K,const vector<V>&T,const unordered_map<V,Pair>&uv){
 const int need=K.n-W.n;if(need<2||need>4)return;
 unordered_set<V> in(T.begin(),T.end());
 bool win[6]={};
 for(auto a=T.begin();a!=T.end();++a){
    auto [u,v]=uv.at(*a);
    if(W.n>=K.n-4){
       ++N5[0];if(port(W,K,port1(u,v))==need)win[0]=1;
    }
    for(auto b=a+1;b!=T.end();++b){
       auto [x,y]=uv.at(*b);
       if(W.n>=K.n-3&&!win[1]){
          Solve P=image(W,K,port1(u,v)),Q=image(W,K,port1(x,y));
          if(P.n>=need-1 || Q.n>=need-1){
             int pn=P.n,qn=Q.n;
             for(V w:Q.a)if(w)P.add(w);
             ++N5[1];if(P.n==need && (pn>=need-1||qn>=need-1))win[1]=1;
          }
       }
       if(u!=x&&v!=y&&need==2&&!win[2]){
          bool exists=in.count(dyad(u,y))||in.count(dyad(x,v))||in.count(dyad(u^x,v^y))
            ||in.count(dyad(u,v^y))||in.count(dyad(x,v^y))||in.count(dyad(u^x,v))||in.count(dyad(u^x,y));
          if(!exists)continue;
          vector<V> G=port1(u,v);auto H=port1(x,y);G.insert(G.end(),H.begin(),H.end());
          ++N5[2];if(port(W,K,G)==need)win[2]=1;
       }
       if(u==x||v==y){
          // one paired-mode direction fixed; the other spans 2 or 3.
          vector<V> G=port1(u,v);auto H=port1(x,y);G.insert(G.end(),H.begin(),H.end());
          if(!win[3]&&need<=3){++N5[3];if(port(W,K,G)==need)win[3]=1;}
          if(!win[4]&&need==2){
            for(auto c=b+1;c!=T.end();++c){
               auto [z,t]=uv.at(*c);
               if (u==x&&(z!=u||!t||t==v||t==y||t==(v^y)))continue;
               if (v==y&&(t!=v||!z||z==u||z==x||z==(u^x)))continue;
               auto H1=port1(z,t);auto X0=G;X0.insert(X0.end(),H1.begin(),H1.end());
               ++N5[4];if(port(W,K,X0)==need){win[4]=1;break;}
            }
          }
       }
    }
 }
 for(int x=0;x<5;++x)T5[x]+=win[x];
}
int main(){
 vector<V> DD;unordered_map<V,Pair> uv;
 for(int a=1;a<128;++a)for(int b=1;b<32;++b){V x=dyad(a,b);DD.push_back(x);uv[x]={a,b};}
 int i,j,n;
 while(cin>>i>>j>>n){
   fill(T5,T5+6,0);fill(N5,N5+6,0);
   Solve S;while(n--){V x;cin>>x;S.add(x);}
   if(S.n!=9)return 2;
   unordered_map<V,vector<V>> look;look.reserve(4096);
   for(V r:DD)look[S.drop(r)].push_back(r);
   auto nil=look[0];vector<V> L;for(auto& u:look)if(u.first)L.push_back(u.first);
   sort(L.begin(),L.end());auto occ=[&](V x){auto i=look.find(x);return i==look.end()?0:i->second.size();};
   long cnt=0,critical=0,critone=0;int one=0,mx=0;
   for(V x:L){
     auto T=nil;for(V a:look[x])T.push_back(a);Solve W,K=S;
     for(V a:T){W.add(a);K.add(a);}one=max(one,W.n);
     if(W.n>=6){++critone;test(W,K,T,uv);}
   }
   for(V x:L)if(occ(x)>1)for(V y:L){
      if(x==y)continue;
      V z=x^y;
      array<V,3> Q{x,y,z};sort(Q.begin(),Q.end());
      V x0=0,y0=0;
      for(V w:Q)if(occ(w)>1){x0=w;break;}
      if(x0!=x)continue;
      for(V w:Q)if(w!=x&&occ(w)){y0=w;break;}
      if(y0!=y)continue;
      ++cnt;
      if(nil.size()+occ(x)+occ(y)+occ(z)<7)continue;
      vector<V> T=nil;for(V t:{x,y,z}){auto d=look.find(t);if(d!=look.end())T.insert(T.end(),d->second.begin(),d->second.end());}
      Solve W,K=S;
      for(V w:T){K.add(w);W.add(w);}
      if(K.n!=11)return 4;
      mx=max(mx,W.n);
      if(W.n<7)continue;
      ++critical;test(W,K,T,uv);
   }
   for(auto a=L.begin();a!=L.end();++a)if(occ(*a)==1)for(auto b=a+1;b!=L.end();++b)if(occ(*b)==1){
      V x=*a,y=*b,z=x^y;
      if(occ(z)!=1||z<y)continue;
      vector<V> T=nil;T.push_back(look[x][0]);T.push_back(look[y][0]);T.push_back(look[z][0]);
      Solve W,K=S;
      for(V w:T){K.add(w);W.add(w);}
      if(K.n!=11)return 4;
      if(W.n<7)continue;
      ++critical;test(W,K,T,uv);
   }
   cout<<i<<" "<<j<<" "<<one<<" "<<cnt<<" "<<mx<<" "<<critone<<" "<<critical;
   for(int a=0;a<5;++a)cout<<" "<<T5[a]<<":"<<N5[a];
   cout<<endl;
 }
}
