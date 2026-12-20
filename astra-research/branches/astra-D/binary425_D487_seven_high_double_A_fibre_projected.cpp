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
#include <unordered_map>
using namespace std;using U=uint32_t;
struct E{
 array<U,15>P{};int r=0;
 bool ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return true;}}return false;}
 U rem(U a)const{for(int j=14;j>=0;j--)if(a>>j&1)a^=P[j];return a;}
};
U pm(U a,U b){U z=0;for(int j=0;j<3;j++)if(a>>j&1)z|=b<<(5*j);return z;}
struct Sub {U mask;int rank;vector<U>B;};
vector<Sub> SS;
array<vector<int>,6>Sd;
unordered_map<U,int>I;
array<array<int,374>,374>J;
void subs(){
 for(U pp=0;pp<32;pp++){
  array<U,5>A{};vector<pair<int,int>>off;int d=__builtin_popcount(pp);
  for(int j=0;j<5;j++)if(pp>>j&1){A[j]=1u<<j;for(int i=0;i<j;i++)if(!(pp>>i&1))off.push_back({j,i});}
  for(U w=0;w<1u<<off.size();w++){
   auto C=A;for(U u=w;u;u&=u-1){auto [j,i]=off[__builtin_ctz(u)];C[j]^=1u<<i;}
   vector<U>B;for(auto u:C)if(u)B.push_back(u);
   U mask=0;for(U x=0;x<1u<<d;x++){U a=0;for(U u=x;u;u&=u-1)a^=B[__builtin_ctz(u)];mask|=1u<<a;}
   assert(!I.contains(mask));I[mask]=SS.size();Sd[d].push_back(SS.size());SS.push_back({mask,d,B});
  }
 }
 assert(SS.size()==374);
 for(size_t i=0;i<SS.size();i++)for(size_t j=0;j<=i;j++){
  U r=0;for(U a=SS[i].mask;a;a&=a-1)for(U b=SS[j].mask;b;b&=b-1)r|=1u<<(__builtin_ctz(a)^__builtin_ctz(b));
  assert(I.contains(r));J[i][j]=J[j][i]=I[r];
 }
}
struct Stats{
 uint64_t patterns=0,nodes=0,pruned=0,rank=0,column=0,menu=0,yes=0;
 map<int,uint64_t>H;
};
struct Search{
 array<U,11>a{},b{};
 vector<pair<U,int>>G;
 vector<array<int,8>>rem;
 Stats&S;
 using State=array<int,8>;
 Search(const vector<U>&Z,Stats&S):S(S){
  assert(Z.size()==11);++S.patterns;
  for(int j=0;j<5;j++)a[j]=Z[j],b[j]=1u<<j;
  for(int i=5;i<11;i++){if(G.empty()||G.back().first!=Z[i])G.push_back({Z[i],0});++G.back().second;}
  sort(G.begin(),G.end(),[](auto u,auto v){return u.second>v.second;});
  rem.resize(G.size()+1);
  for(int i=int(G.size())-1;i>=0;i--)for(int f=1;f<8;f++)rem[i][f]=rem[i+1][f]+(__builtin_parity(f&G[i].first)?G[i].second:0);
 }
 void finish(){
  E L;for(int j=0;j<11;j++)L.ins(pm(a[j],b[j]));if(L.r!=11)return;++S.rank;
  for(U f=1;f<32;f++){E P;for(int i=0;i<11;i++)if(__builtin_parity(f&b[i]))P.ins(a[i]);if(P.r!=3)return;}
  ++S.column;
  array<U,8>T{};
  for(U x=1;x<8;x++)for(U y=1;y<32;y++)if(!L.rem(pm(x,y)))T[x]|=1u<<y;
  E P=L;
  for(U x=1;x<8;x++)for(U y=x+1;y<8;y++)if(y<(x^y)){
   for(U q=T[x];q;q&=q-1)for(U r=T[y];r;r&=r-1){
    const U u=__builtin_ctz(q),v=__builtin_ctz(r);
    if(T[x^y]>>(u^v)&1)P.ins(pm(x,v));
   }
  }
  ++S.H[P.r-11];if(P.r!=15)return;++S.yes;
  cout<<"PASS";for(int i=0;i<11;i++)cout<<' '<<a[i]<<' '<<b[i];cout<<'\n';
 }
 bool potential(const State&Q,size_t k){
  for(int f=1;f<8;f++)if(SS[Q[f]].rank+rem[k][f]<5)return false;
  return true;
 }
 void dfs(size_t p,int i,State Q){
  ++S.nodes;if(!potential(Q,p)){++S.pruned;return;}
  if(p==G.size()){assert(i==11);++S.menu;return finish();}
  auto [x,d]=G[p];
  for(int sub:Sd[d]){
   const auto&C=SS[sub].B;for(int t=0;t<d;t++)a[i+t]=x,b[i+t]=C[t];
   State W=Q;for(int f=1;f<8;f++)if(__builtin_parity(f&x))W[f]=J[Q[f]][sub];
   dfs(p+1,i+d,W);
  }
 }
 void run(){
  State Q{};Q.fill(I[1]);
  for(int i=0;i<5;i++)for(int f=1;f<8;f++)if(__builtin_parity(f&a[i]))Q[f]=J[Q[f]][I[1u|(1u<<b[i])]];
  dfs(0,5,Q);
 }
};
int main(){
 subs();string line;Stats S;
 while(getline(cin,line)){
  vector<U>Z;istringstream I(line);U v;while(I>>v)Z.push_back(v);
  if(Z.empty())continue;
  Search(Z,S).run();
  cout<<"progress "<<S.patterns<<" nodes "<<S.nodes<<" menu "<<S.menu<<" positives "<<S.yes<<endl;
 }
 cout<<"SUMMARY patterns "<<S.patterns<<" nodes "<<S.nodes<<" pruned "<<S.pruned<<" menu "<<S.menu<<" rank "<<S.rank<<" column "<<S.column<<" positives "<<S.yes;
 for(auto [r,n]:S.H)cout<<" diag "<<r<<' '<<n;
 cout<<endl;
}
