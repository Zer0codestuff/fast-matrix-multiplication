#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using u64=std::uint64_t;
using U=__uint128_t;
struct Space{
 std::array<U,128> p{};int n=0;
 bool push(U x){
  for(int j=127;j>=0;--j)if(x>>j&1){if(!p[j]){p[j]=x;++n;return true;}x^=p[j];}
  return false;
 }
 U quotient(U x)const{
  for(int j=127;j>=0;--j)if(x>>j&1)x^=p[j];
  return x;
 }
};
int main(){
 int m;std::cin>>m;assert(m==14);
 std::array<std::vector<u64>,3>T;
 int sz[3]={};
 for(int k=0;k<3;++k){
  std::array<u64,64>b{},c{};
  for(int i=0;i<m;++i){
   u64 x,v=0;std::cin>>x;
   for(int j=0;j<64;++j)if(x>>j&1){
    if(!b[j]){b[j]=x;c[j]=(u64(1)<<sz[k]++);}
    x^=b[j];v^=c[j];
   }
   assert(!x);T[k].push_back(v);
  }
 }
 assert(sz[0]==11&&sz[1]==9&&sz[2]==8);
 auto pair=[&](u64 b,u64 c){
  U z=0;
  for(int i=0;i<sz[1];++i)if(b>>i&1)z|=U(c)<<(i*sz[2]);
  return z;
 };
 Space target;
 for(int u=0;u<sz[0];++u){
  U z=0;
  for(int i=0;i<m;++i)if(T[0][i]>>u&1)z^=pair(T[1][i],T[2][i]);
  assert(target.push(z));
 }
 std::map<U,std::vector<U>> G;
 size_t count=0;
 for(unsigned b=1;b<(1u<<sz[1]);++b)for(unsigned c=1;c<(1u<<sz[2]);++c){
  U z=pair(b,c);G[target.quotient(z)].push_back(z);++count;
 }
 Space Z;
 for(U x:G.at(0))assert(Z.push(x));
 std::vector<U>P;
 std::vector<int> productive_dims;
 for(auto&[q,V]:G){
  if(!q||V.size()<2)continue;
  Space A=Z;
  for(U v:V)A.push(v^V.front());
  if(A.n>Z.n){P.push_back(q);productive_dims.push_back(A.n-Z.n);}
 }
 int max_dim=*std::max_element(productive_dims.begin(),productive_dims.end());
 assert(1+max_dim+Z.n<target.n);
 std::set<std::array<U,3>> checked;
 int max_dim_total=0;
 auto check=[&](U q,U t){
  std::array<U,3>S{q,t,q^t};std::sort(S.begin(),S.end());
  if(!checked.insert(S).second)return;
  // Direct span of complete dyad fibres, then Grassmann dimension formula,
  // independent of choosing a representative or computing B_c per grade.
  Space W=Z, WG;
  for(U q:S){
   if(!q)continue;
   auto f=G.find(q);if(f==G.end())continue;
   WG.push(q);
   for(U x:f->second)W.push(x);
  }
  max_dim_total=std::max(max_dim_total,W.n-WG.n);
 };
 for(U v:P)check(v,0);
 for(size_t i=0;i<P.size();++i)for(size_t j=i+1;j<P.size();++j)check(P[i],P[j]);
 std::cout<<"all "<<count<<" rank-one atoms, "<<G.size()-1<<" nonzero grades, "<<P.size()
  <<" productive grades, rank "<<Z.n<<" at grade-zero, max single gain "<<max_dim
  <<", "<<checked.size()<<" exact span checks, max internal dimension "<<max_dim_total<<" / "<<target.n<<"\n";
 assert(count==130305&&G.size()==127592&&P.size()==32&&checked.size()==486&&max_dim_total==10);
 assert(max_dim_total<target.n);
}
