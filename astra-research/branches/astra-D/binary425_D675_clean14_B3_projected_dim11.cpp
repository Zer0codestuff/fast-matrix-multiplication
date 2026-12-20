#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <sstream>
#include <map>
#include <vector>
using namespace std;using U=uint32_t;
struct E{
 array<U,16>P{};int r=0;
 bool ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return true;}}return false;}
 U rem(U a)const{for(int j=15;j>=0;j--)if(a>>j&1)a^=P[j];return a;}
};
U pm(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(4*j);return z;}
struct Sub {U mask;int rank;vector<U>B;};
vector<Sub> SS;
array<vector<int>,5>Sd;
array<int,65536>I;
array<array<int,67>,67>J;
void subs(){
 I.fill(-1);
 for(U mask=1;mask<65536;mask+=2){
  if(__builtin_popcount(mask)&(__builtin_popcount(mask)-1))continue;
  E P;vector<U>B;for(U x=mask;x;x&=x-1){U a=__builtin_ctz(x);if(P.ins(a))B.push_back(a);}
  if((1u<<P.r)!=unsigned(__builtin_popcount(mask)))continue;
  I[mask]=SS.size();Sd[P.r].push_back(SS.size());SS.push_back({mask,P.r,B});
 }
 assert(SS.size()==67);
 for(size_t i=0;i<SS.size();i++)for(size_t j=0;j<SS.size();j++){
  U r=0;for(U a=SS[i].mask;a;a&=a-1)for(U b=SS[j].mask;b;b&=b-1)r|=1u<<(__builtin_ctz(a)^__builtin_ctz(b));
  assert(I[r]>=0);J[i][j]=I[r];
 }
}
struct Stats{
 uint64_t patterns=0,nodes=0,pruned=0,rank=0,column=0,menu=0,yes=0;
 map<int,uint64_t>H;
};
struct Search{
 int k,N,m,D;
 array<U,11>a{},b{};
 vector<pair<U,int>>G;
 vector<array<int,16>>rem;
 Stats&S;
 using State=array<int,16>;
 Search(int k,const vector<U>&Z,Stats&S):k(k),N(14-k),m(16-N),S(S){
  assert(Z.size()==unsigned(N));++S.patterns;
  for(int j=0;j<4;j++)a[j]=Z[j],b[j]=1u<<j;
  for(int i=4;i<N;i++){if(G.empty()||G.back().first!=Z[i])G.push_back({Z[i],0});++G.back().second;}
  // Process highly constrained larger blocks first (normalization unaffected).
  sort(G.begin(),G.end(),[](auto u,auto v){return u.second>v.second;});
  rem.resize(G.size()+1);
  for(int i=int(G.size())-1;i>=0;i--)for(int f=1;f<16;f++)rem[i][f]=rem[i+1][f]+(__builtin_parity(f&G[i].first)?G[i].second:0);
 }
 void finish(){
  E L;for(int j=0;j<N;j++)L.ins(pm(a[j],b[j]));if(L.r!=N)return;++S.rank;
  for(U f=1;f<16;f++){E P;for(int i=0;i<N;i++)if(__builtin_parity(f&b[i]))P.ins(a[i]);if(P.r!=4)return;}
  ++S.column;
  array<U,16>T{};
  for(U x=1;x<16;x++)for(U y=1;y<16;y++)if(!L.rem(pm(x,y)))T[x]|=1u<<y;
  E P=L;
  for(U x=1;x<16;x++)for(U y=x+1;y<16;y++)if(y<(x^y)){
   for(U q=T[x];q;q&=q-1)for(U r=T[y];r;r&=r-1){
    const U u=__builtin_ctz(q),v=__builtin_ctz(r);
    if(T[x^y]>>(u^v)&1)P.ins(pm(x,v));
   }
  }
  ++S.H[P.r-N];if(P.r!=16)return;++S.yes;
  cout<<"PASS";for(int i=0;i<N;i++)cout<<' '<<a[i]<<' '<<b[i];cout<<'\n';
 }
 bool potential(const State&Q,size_t k){
  for(int f=1;f<16;f++)if(SS[Q[f]].rank+rem[k][f]<4)return false;
  return true;
 }
 void dfs(size_t p,int i,State Q){
  ++S.nodes;if(!potential(Q,p)){++S.pruned;return;}
  if(p==G.size()){assert(i==N);++S.menu;return finish();}
  auto [x,d]=G[p];
  for(int sub:Sd[d]){
   const auto&C=SS[sub].B;for(int t=0;t<d;t++)a[i+t]=x,b[i+t]=C[t];
   State W=Q;for(int f=1;f<16;f++)if(__builtin_parity(f&x))W[f]=J[Q[f]][sub];
   dfs(p+1,i+d,W);
  }
 }
 void run(){
  State Q{};Q.fill(I[1]);
  for(int i=0;i<4;i++)for(int f=1;f<16;f++)if(__builtin_parity(f&a[i]))Q[f]=J[Q[f]][I[1u|(1u<<b[i])]];
  dfs(0,4,Q);
 }
};
int main(int argc,char**argv){
 subs();int k=stoi(argv[1]);string line;Stats S;U j=0,lo=1,hi=1000000;if(argc>3)lo=stoi(argv[2]),hi=stoi(argv[3]);
 while(getline(cin,line)){
  vector<U>Z;istringstream I(line);U v;while(I>>v)Z.push_back(v);
  if(Z.empty())continue;
  if(++j<lo||j>hi)continue;
  Search(k,Z,S).run();
  cerr<<"progress "<<j<<' '<<S.patterns<<" nodes "<<S.nodes<<" menu "<<S.menu<<" positives "<<S.yes<<endl;
 }
 cout<<"SUMMARY range "<<lo<<' '<<hi<<" fibre "<<k<<" patterns "<<S.patterns<<" nodes "<<S.nodes<<" pruned "<<S.pruned<<" menu "<<S.menu<<" rank "<<S.rank<<" column "<<S.column<<" positives "<<S.yes;
 for(auto [r,n]:S.H)cout<<" diag "<<r<<' '<<n;
 cout<<endl;
}
