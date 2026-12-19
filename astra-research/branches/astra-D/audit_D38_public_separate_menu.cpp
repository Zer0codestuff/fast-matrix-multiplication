#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using P=array<int64_t,3>;
P cross(P a,P b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
int64_t dot(P a,P b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
bool zero(P x){return x[0]==0&&x[1]==0&&x[2]==0;}
int main() {
 int M;cin>>M;
 for(int h=0;h<M;h++){
   int sid,j,r,q,k;cin>>sid>>j>>r>>q>>k;
   vector<P> G(q);for(P &p:G)for(auto &u:p)cin>>u;
   vector<vector<P>> A(r),B(r);
   for(int t=0;t<r;t++)for(auto *X:{&A[t],&B[t]}){int d;cin>>d;X->resize(d);for(P &p:*X)for(auto &z:p)cin>>z;}
   vector<array<uint64_t,2>> C(k);for(auto &m:C)cin>>m[0]>>m[1];
   vector<uint64_t> ax(q),bx(q);
   for(int v=0;v<q;v++)for(int t=0;t<r;t++){
    if(all_of(A[t].begin(),A[t].end(),[&](P x){return dot(G[v],x)==0;}))ax[v]|=1ull<<t;
    if(all_of(B[t].begin(),B[t].end(),[&](P x){return zero(cross(G[v],x));}))bx[v]|=1ull<<t;
   }
   map<uint64_t,int> target;
   for(int i=0;i<k;i++)target.emplace((C[i][0]<<r)|C[i][1],i);
   vector<array<int,3>> witness(k,{-1,-1,-1});
   for(int v=0;v<q&&!target.empty();v++)for(int w=0;w<q&&!target.empty();w++)if(v!=w){
     P n=cross(G[v],G[w]);if(zero(n))continue;
     uint64_t mask=0;for(int t=0;t<r;t++)if(all_of(B[t].begin(),B[t].end(),[&](P x){return dot(n,x)==0;}))mask|=1ull<<t;
     for(int u=0;u<q&&!target.empty();u++)if(dot(n,G[u])){
       auto z=target.find(((mask|ax[u])<<r)|(bx[w]|(ax[u]&ax[v])));
       // C is a maximal exact mask antichain, so any domination must be equality.
       if(z!=target.end()){witness[z->second]={u,v,w};target.erase(z);}
     }
   }
   cout<<sid<<" "<<j<<" "<<q<<" "<<k<<" "<<target.size();
   for(auto &[m,i]:target)cout<<" "<<i;cout<<"\n";
 }
}
