#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>
using namespace std;
using Row=vector<pair<int,int>>;
pair<int64_t,int64_t> score(vector<Row>&X,vector<Row>&Y,int n){
 int64_t d=1;for(auto&r:X)d=lcm(d,int64_t(r.size()));
 vector<vector<int64_t>> G(n,vector<int64_t>(n));int64_t e0=0;
 for(unsigned r=0;r<X.size();++r){
 int64_t a=d*Y[r].size()/X[r].size();e0+=a*X[r].size()*X[r].size();
 for(auto[i,p]:X[r])for(auto[j,q]:X[r])G[i][j]+=a*p*q;
 }
 vector<vector<int64_t>> E(n,vector<int64_t>(n));
 vector<array<int64_t,4>> triangles;int64_t trace=0;
 vector<vector<int>> adj(n);
 for(int i=0;i<n;++i){trace+=G[i][i];for(int j=i+1;j<n;++j)if(G[i][j]){
 E[i][j]=abs(G[i][j]);trace+=2*E[i][j];adj[i].push_back(j);}}
 for(int i=0;i<n;++i)for(int j:adj[i]){
   auto a=G[i][j];auto b1=upper_bound(adj[i].begin(),adj[i].end(),j), b2=adj[j].begin();
   while(b1!=adj[i].end() && b2!=adj[j].end()){
     if(*b1<*b2){++b1;continue;}if(*b2<*b1){++b2;continue;}
     int k=*b1;++b1;++b2;
     auto b=G[i][k],c=G[j][k];if((a<0)^(b<0)^(c<0))triangles.push_back({min({abs(a),abs(b),abs(c)}),i,j,k});
   }
 }
 sort(triangles.rbegin(),triangles.rend());
 for(auto[_,i,j,k]:triangles){int64_t z=min({E[i][j],E[i][k],E[j][k]});E[i][j]-=z;E[i][k]-=z;E[j][k]-=z;trace-=3*z;}
 return {trace,d};
}
int main(){int n,r;while(cin>>n>>r){vector<Row>U(r),V(r);
 for(auto X:{&U,&V})for(auto&v:*X){int t;cin>>t;for(int j=0;j<t;++j){int i,c;cin>>i>>c;v.push_back({i,c});}}
 auto [a,b]=score(U,V,n);auto [c,d]=score(V,U,n);int64_t e=0;for(int j=0;j<r;++j)e+=U[j].size()*V[j].size();
 cout<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<e<<"\n";
 }}
