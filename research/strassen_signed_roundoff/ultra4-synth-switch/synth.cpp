#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <utility>
#include <vector>
using namespace std;
using Row=vector<pair<int,int>>;
using Path=pair<Row,Row>;
int U[7][4]={{1,0,0,1},{0,0,1,1},{1,0,0,0},{0,0,0,1},{1,1,0,0},{-1,0,1,0},{0,1,0,-1}};
int V[7][4]={{1,0,0,1},{1,0,0,0},{0,1,0,-1},{-1,0,1,0},{0,0,0,1},{1,1,0,0},{0,0,1,1}};
int W[7][4]={{1,0,0,1},{0,1,0,-1},{0,0,1,1},{1,1,0,0},{-1,0,1,0},{0,0,0,1},{1,0,0,0}};
struct K{array<Row,7> u,v;array<array<int,4>,7> w;};
K local[2][4];int kDepth=2,hmask=13;
void init(){
 for(int s=0;s<2;++s)for(int e=0;e<4;++e)for(int r=0;r<7;++r)for(int a=0;a<4;++a){
  int row=e>>1,inner=e&1,col=row^s;
  int i=a^(2*row+inner),j=a^(2*inner+col),l=a^(2*col+row);
  if(U[r][a])local[s][e].u[r].push_back({i,U[r][a]});
  if(V[r][a])local[s][e].v[r].push_back({j,V[r][a]});
  local[s][e].w[r][l]=W[r][a];
 }
}
Row kron(const Row&a,const Row&b){
 Row o;o.reserve(a.size()*b.size());for(auto[i,x]:a)for(auto[j,y]:b)o.push_back({i*4+j,x*y});return o;
}
struct Schedule{array<unsigned,8> m{};}; // For non-root levels: seven packed two-bit options per parent rank.
void paths(vector<Path>*z,const Schedule &c,int d,int sw,int parent,const array<int,8>&g,const Row&u,const Row&v){
 if(d==kDepth){z[sw].push_back({u,v});return;}
 int e=d?c.m[d]>>(2*parent)&3:0;const auto& K=local[sw][e];
 for(int r=0;r<7;++r)if(K.w[r][g[d]])paths(z,c,d+1,sw^(hmask>>r&1),r,g,kron(u,K.u[r]),kron(v,K.v[r]));
}
int64_t gram(const vector<Path>&Z,int n,int side){
 // All row support sizes are powers of two dividing sqrt(n).
 int64_t d=1<<kDepth;
 vector<vector<int64_t>> G(n,vector<int64_t>(n));int64_t trace=0;
 for(auto&z:Z){auto&X=side?z.second:z.first;auto&Y=side?z.first:z.second;
  int64_t a=d*Y.size()/X.size();
  for(auto[i,p]:X)for(auto[j,q]:X)G[i][j]+=a*p*q;
 }
 vector<vector<int64_t>> E(n,vector<int64_t>(n));vector<vector<int>> adj(n);
 vector<array<int64_t,4>> triangles;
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
 return trace;
}
array<int64_t,2> score(const Schedule& c,bool all,bool dump=false){
 int n=1<<(2*kDepth);array<int64_t,2> maxi{};static const Row one={{0,1}};
 for(int j=0;j<n;++j){array<int,8>d{};int tmp=j;bool light=true;
  for(int k=kDepth-1;k>=0;--k){d[k]=tmp&3;tmp>>=2;light=light&&(d[k]<2);}
  if(!all&&!light)continue;
  int64_t tr[2][2][2]={};
  for(int s=0;s<2;++s){vector<Path> z[2];paths(z,c,0,s,0,d,one,one);
    for(int t=0;t<2;++t)for(int k=0;k<2;++k)tr[s][t][k]=gram(z[t],n,k);}
  if(dump){cout<<j;for(auto&r:tr)for(auto&c:r)for(auto q:c)cout<<" "<<q;cout<<"\n";}
  for(int t=0;t<2;++t)for(int k=0;k<2;++k)maxi[k]=max(maxi[k],tr[0][t][k]+tr[1][t][k]);
 }
 return maxi;
}
bool sym(const Schedule& c){int p[]={0,4,3,2,1,6,5};
  for(int d=1;d<kDepth;++d)for(int r=0;r<7;++r)if((c.m[d]>>(2*r)&3)!=(c.m[d]>>(2*p[r])&3))return false;
  return true;
}
void info(const Schedule& c,array<int64_t,2>s){
 for(int i=1;i<kDepth;++i)cout<<c.m[i]<<" ";cout<<s[0]<<" "<<s[1]<<" "<<sym(c)<<"\n";
}
int main(int argc,char**argv){
 init();kDepth=stoi(argv[1]);string mode=argv[2];Schedule c;
 if(mode=="dump"){for(int i=1;i<kDepth;++i)c.m[i]=stoi(argv[2+i]);auto v=score(c,true,true);info(c,v);return 0;}
 if(mode=="sweep"){
   array<int64_t,2> best={1ll<<30,1ll<<30};int wins=0,all=0,symwins=0;
   for(unsigned m=0;m<16384;++m){++all;c.m[1]=m;auto s=score(c,true);auto val=s[0]*s[1],b=best[0]*best[1];
     if(val<b){info(c,s);best=s;wins=0;symwins=0;}
     if(val<=b){++wins;symwins+=sym(c);}
   }
   cout<<"count "<<all<<" ties "<<wins<<" symmetric "<<symwins<<" exact scaled product "<<best[0]*best[1]<<"\n";
   return 0;
 }
 if(mode=="walk"){
  unsigned seed=argc>3?stoi(argv[3]):42,nit=argc>4?stoi(argv[4]):600;mt19937 rng(seed);array<int64_t,2> best=score(c,false);Schedule record=c;info(c,best);
  auto enter=[&](Schedule a){auto s=score(a,false);if(s[0]*s[1]<best[0]*best[1]){best=s;record=a;info(a,s);cout.flush();}};
  // Preserve the rank-pair symmetry, so 2^depth canonical output words suffice.
  int p[]={0,4,3,2,1,6,5};
  for(unsigned it=0;it<nit;++it){Schedule a=record;
   if(it%13==12){for(int d=1;d<kDepth;++d)for(int r=0;r<7;++r)if(r<=p[r]){unsigned x=rng()%4;a.m[d]&=~((3u<<(2*r))|(3u<<(2*p[r])));a.m[d]|=(x<<(2*r))|(x<<(2*p[r]));}}
   else {for(int j=0;j<(it%6==0?3:1);++j){int d=1+rng()%(kDepth-1),r=rng()%7;unsigned x=rng()%4;a.m[d]&=~((3u<<(2*r))|(3u<<(2*p[r])));a.m[d]|=(x<<(2*r))|(x<<(2*p[r]));}}
   enter(a);
  }
  auto s=score(record,true);cout<<"FINAL ";info(record,s);return 0;
 }
}
