#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<int,3>;
P cross(P a,P b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
int dot(P a,P b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
int main() {
 int M;cin>>M;
 for(int h=0;h<M;h++){
   int sid,j,r,p;cin>>sid>>j>>r>>p;
   vector<P> G;
   for(int a=0;a<p;a++)for(int b=0;b<p;b++)for(int c=0;c<p;c++){
      P x={a,b,c};int u=a?a:(b?b:c);if(u==1)G.push_back(x);
   }
   int q=G.size();
   vector<vector<P>> A(r),B(r);
   for(int t=0;t<r;t++)for(auto *X:{&A[t],&B[t]}){int d;cin>>d;X->resize(d);for(P &p:*X)for(auto &z:p)cin>>z;}
   auto zero=[&](P x){return x[0]%p==0&&x[1]%p==0&&x[2]%p==0;};
   vector<uint64_t> ax(q),bx(q);
   for(int v=0;v<q;v++)for(int t=0;t<r;t++){
    if(all_of(A[t].begin(),A[t].end(),[&](P x){return dot(G[v],x)%p==0;}))ax[v]|=1ull<<t;
    if(all_of(B[t].begin(),B[t].end(),[&](P x){return zero(cross(G[v],x));}))bx[v]|=1ull<<t;
   }
   unordered_map<uint64_t,array<int,3>> U;
   for(int v=0;v<q;v++)for(int w=0;w<q;w++)if(v!=w){
     P n=cross(G[v],G[w]);if(zero(n))continue;
     uint64_t mask=0;for(int t=0;t<r;t++)if(all_of(B[t].begin(),B[t].end(),[&](P x){return dot(n,x)%p==0;}))mask|=1ull<<t;
     for(int u=0;u<q;u++)if(dot(n,G[u])%p){
       auto key=((mask|ax[u])<<r)|(bx[w]|(ax[u]&ax[v]));
       U.try_emplace(key,array<int,3>{u,v,w});
     }
   }
   vector<pair<uint64_t,array<int,3>>> V(U.begin(),U.end()),F;
   sort(V.begin(),V.end(),[](auto a,auto b){return __builtin_popcountll(a.first)>__builtin_popcountll(b.first);});
   for(auto &[x,W]:V){bool ok=true;for(auto &[y,Y]:F)if((x|y)==y){ok=false;break;}if(ok)F.push_back({x,W});}
   cout<<sid<<" "<<j<<" "<<p<<" "<<U.size()<<" "<<F.size()<<"\n";
   for(auto &[u,W]:F){cout<<(u>>r)<<" "<<(u&((1ull<<r)-1));for(int q:W)for(int z:G[q])cout<<" "<<z;cout<<"\n";}
 }
}
