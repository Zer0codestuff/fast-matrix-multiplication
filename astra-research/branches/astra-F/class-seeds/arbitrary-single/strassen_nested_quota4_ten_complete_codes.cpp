#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
#include <set>
#include <map>
using U=uint32_t;
struct Lin {std::array<unsigned,10> A{};unsigned r=0;
 bool add(unsigned x){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;++r;return true;}x^=A[t];}return false;}
};
U action(U x,const std::array<unsigned,4>&F){U z=0;for(;x;x&=x-1)z^=F[__builtin_ctz(x)];return z;}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 std::array<std::array<unsigned,4>,4>gen{{{2,1,4,8},{1,4,2,8},{1,2,8,4},{3,2,4,8}}};
 std::array<std::array<unsigned,15>,4> mv{};
 for(unsigned k=0;k<4;k++)for(unsigned i=0;i<15;i++)mv[k][i]=2*(action(i+1,gen[k])-1);
 std::vector<U> V;std::unordered_set<U> R;R.reserve(2100000);
 auto make=[&](auto &self,unsigned e,unsigned rem,U z,Lin H)->void{
  if(rem>3*(15-e))return;
  if(e==15){if(H.r==4){V.push_back(z);assert(R.insert(z).second);}return;}
  for(unsigned k=0;k<=std::min(rem,3u);k++){auto B=H;if(k)B.add(e+1);self(self,e+1,rem-k,z|(k<<(2*e)),B);}
 };make(make,0,10,0,{});
 std::sort(V.begin(),V.end());
 struct Row{U key,n;};std::vector<Row>P;
 for(U z:V)if(R.erase(z)){
  std::vector<U> Q{z};std::unordered_set<U> S{z};
  for(unsigned i=0;i<Q.size();i++)for(const auto &g:mv){
   U v=0;for(unsigned e=0;e<15;e++)v|=((Q[i]>>(2*e))&3)<<g[e];
   if(S.insert(v).second){assert(R.erase(v));Q.push_back(v);}
  }
  assert(20160%Q.size()==0);
  P.push_back({z,unsigned(Q.size())});
 }
 assert(R.empty());std::cout<<P.size()<<'\n';uint64_t wt=0;std::map<unsigned,unsigned> Cc;
 for(unsigned i=0;i<P.size();i++){
  const auto [z,orbit]=P[i];unsigned active=0;std::vector<unsigned> a;
  for(unsigned e=0;e<15;e++)if(unsigned h=z>>(2*e)&3){++active;for(unsigned j=0;j<h;j++)a.push_back(e+1);}
  assert(a.size()==10);std::array<std::vector<unsigned>,5>L;Lin B;std::vector<unsigned> J;
  for(unsigned wt=0;wt<=10;wt++)for(unsigned u=1;u<1024;u++)if(__builtin_popcount(u)==wt){
   unsigned t=0;for(unsigned v=u;v;v&=v-1)t^=a[__builtin_ctz(v)];if(t)continue;
   if(wt<=4)L[wt].push_back(u);
   if(B.add(u))J.push_back(u);
  }
  assert(J.size()==6);wt+=orbit;++Cc[active];
  std::cout<<i<<' '<<orbit<<' '<<active<<' '<<L[2].size()<<' '<<L[3].size()<<' '<<L[4].size();
  for(unsigned t:a)std::cout<<' '<<t;for(unsigned u:J)std::cout<<' '<<u;
  for(unsigned k=2;k<=4;k++)for(unsigned u:L[k])std::cout<<' '<<u;
  std::cout<<'\n';
 }
 assert(wt==V.size());std::cerr<<"GL4 quotient multisets "<<V.size()<<" orbits "<<P.size();
 for(auto [k,v]:Cc)std::cerr<<' '<<k<<':'<<v;std::cerr<<'\n';
}
