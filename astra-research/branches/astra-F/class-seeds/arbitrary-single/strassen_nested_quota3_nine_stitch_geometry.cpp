#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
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
 unsigned n,m,h;std::cin>>n>>m>>h;
 std::vector<std::array<unsigned,7>> A(n);
 std::vector<std::array<uint16_t,65536>> B(m);
 for(auto &a:A)for(auto &u:a)std::cin>>u;
 for(auto &b:B){
  unsigned p[16];for(unsigned &x:p)std::cin>>x;
  for(unsigned u=1;u<65536;u++)b[u]=b[u&(u-1)]|(1<<p[__builtin_ctz(u)]);
 }
 for(const auto& a:A){std::unordered_set<unsigned>S;for(unsigned x:a){assert(x<7);S.insert(x);}assert(S.size()==7);}
 std::vector<T> inp(h);std::unordered_set<T,Hash> rem;
 for(auto &u:inp){for(auto &v:u)std::cin>>v;assert(rem.insert(u).second);}
 std::vector<std::pair<T,unsigned>> R;
 uint64_t wt=0;
 for(const auto& u:inp)if(rem.erase(u)){
  T least=u;
  std::unordered_set<T,Hash> S{u};std::vector<T> Q{u};
  for(unsigned j=0;j<Q.size();j++){
   const auto x=Q[j];
   auto put=[&](const T& y){if(S.insert(y).second){Q.push_back(y);rem.erase(y);least=std::min(least,y);}};
   for(const auto &a:A){T y;for(unsigned e=0;e<7;e++)y[e]=x[a[e]];put(y);}
   for(const auto &b:B){T y;for(unsigned e=0;e<7;e++)y[e]=b[x[e]];put(y);}
  }
  assert(1296%Q.size()==0);
  R.emplace_back(least,Q.size());wt+=Q.size();
 }
 assert(rem.empty());std::sort(R.begin(),R.end());
 for(const auto& [x,w]:R){for(auto u:x)std::cout<<u<<' ';std::cout<<w<<'\n';}
 std::cerr<<"normalized seed states "<<h<<" actual orbits "<<R.size()<<" actual geometries "<<wt<<'\n';
}
