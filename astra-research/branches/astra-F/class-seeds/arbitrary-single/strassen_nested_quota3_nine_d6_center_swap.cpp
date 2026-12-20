#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using T=std::array<uint16_t,7>;
struct Hash {
 size_t operator()(const T& a) const {
  uint64_t x=(uint64_t(a[0])<<48)|(uint64_t(a[1])<<32)|(uint64_t(a[2])<<16)|a[3];
  uint64_t y=(uint64_t(a[4])<<32)|(uint64_t(a[5])<<16)|a[6];
  x^=(y+(x<<12)+(x>>31))*0x9E3779B97F4A7C15ULL;
  x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL;return x^(x>>27);
 }
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 unsigned n,m;std::cin>>n>>m;
 struct Act{std::array<unsigned,7>P;std::array<uint16_t,65536>M;};
 std::vector<Act>A(n);
 for(auto &a:A){
  for(unsigned &u:a.P)std::cin>>u;
  std::array<unsigned,16> C;for(unsigned &u:C)std::cin>>u;
  for(unsigned u=1;u<65536;u++)a.M[u]=a.M[u&(u-1)]|(1<<C[__builtin_ctz(u)]);
 }
 struct Row{unsigned id,w;T f,g;};std::vector<Row> R(m);
 std::unordered_map<T,unsigned,Hash> need;
 std::map<unsigned,unsigned> weight,paired;
 for(auto &r:R){
  std::cin>>r.id>>r.w;
  for(auto &u:r.f)std::cin>>u;
  for(auto &u:r.g)std::cin>>u;
  assert(need.emplace(r.g,r.id).second);weight[r.id]=r.w;
 }
 for(const auto &[id,w,f,g]:R){
  std::unordered_set<T,Hash>S{f};std::vector<T> Q{f};
  for(unsigned j=0;j<Q.size();j++){
   const auto x=Q[j];
   if(auto i=need.find(x);i!=need.end()){assert(paired.emplace(i->second,id).second);assert(weight[i->second]==w);}
   for(const auto &a:A){T y;for(unsigned e=0;e<7;e++)y[a.P[e]]=a.M[x[e]];if(S.insert(y).second)Q.push_back(y);}
  }
  assert(Q.size()==w);
 }
 unsigned shifted=0;
 assert(paired.size()==m);
 for(auto [i,j]:paired){assert(paired.at(j)==i);shifted+=(i!=j);std::cout<<i<<' '<<j<<' '<<weight[i]<<'\n';}
 std::cerr<<"old orbit count "<<m<<" exchanged "<<shifted<<" retained under transpose "<<m-shifted/2<<'\n';
}
