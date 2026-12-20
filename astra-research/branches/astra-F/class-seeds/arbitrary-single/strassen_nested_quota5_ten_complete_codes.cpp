#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint32_t;using W=uint64_t;
using Split=std::array<unsigned,5>;
U encode(const Split&X){U a=0;for(unsigned x:X){assert(x<32&&x);a=(a<<5)|x;}return a;}
Split decode(U x){Split Q;for(int j=4;j>=0;j--){Q[j]=x&31;x>>=5;}assert(!x);return Q;}
std::vector<std::array<unsigned,32>> perms;
std::unordered_map<U,U> memo;
U canon(Split Q){
 std::sort(Q.begin(),Q.end());const U z=encode(Q);
 if(auto i=memo.find(z);i!=memo.end())return i->second;
 U best=~U(0);std::vector<U> F;
 for(const auto&A:perms){Split S=Q;for(unsigned &x:S)x=A[x];std::sort(S.begin(),S.end());const U u=encode(S);F.push_back(u);best=std::min(best,u);}
 for(U q:F)memo[q]=best;
 return best;
}
struct Lin {
 std::array<unsigned,10>P{};unsigned r=0;
 bool add(unsigned x){while(x){const unsigned t=31-__builtin_clz(x);assert(t<10);if(!P[t]){P[t]=x;++r;return true;}x^=P[t];}return false;}
};
int main(){
 Split I{0,1,2,3,4};
 do{
  std::array<unsigned,32>P{};
  for(unsigned u=0;u<32;u++)for(unsigned j=0;j<5;j++)if(u>>j&1)P[u]|=1<<I[j];
  perms.push_back(P);
 }while(std::next_permutation(I.begin(),I.end()));
 assert(perms.size()==120);
 std::set<U>S;Split X;std::array<unsigned,32>cnt{};
 for(unsigned a=1;a<32;a<<=1)cnt[a]=1;
 unsigned raw=0;auto rec=[&](auto &self,unsigned d,unsigned s)->void{
  if(d==5){++raw;S.insert(canon(X));return;}
  for(unsigned x=s;x<32;x++)if(cnt[x]<3){
   ++cnt[x];X[d]=x;self(self,d+1,x);--cnt[x];
  }
 };rec(rec,0,1);
 std::ofstream alias("strassen_nested_quota5_ten_complete_codes_alias_m0.txt");assert(alias);
 std::set<U> all=S;std::vector<std::pair<U,unsigned>> orb;unsigned count=0;
 while(!S.empty()){
  const U p=*S.begin();S.erase(p);std::vector<U> V{p};
  for(unsigned i=0;i<V.size();i++){
   const Split G=decode(V[i]);
   for(unsigned j=0;j<5;j++){
    const unsigned x=G[j];if((x&(x-1))==0)continue;
    for(unsigned t=0;t<5;t++)if(x>>t&1){
     Split H=G;H[j]=1<<t;for(unsigned &u:H)if(u>>t&1)u^=x^(1<<t);
     const U y=canon(H);assert(all.count(y));
     if(S.erase(y))V.push_back(y);
    }
   }
  }
  count+=V.size();for(U u:V)alias<<orb.size()<<' '<<u<<'\n';orb.emplace_back(p,V.size());
 }
 assert(count==all.size());
 std::cout<<orb.size()<<'\n';
 for(unsigned id=0;id<orb.size();id++){
  const auto [p,w]=orb[id];const Split G=decode(p);
  std::array<unsigned,10> Q{1,2,4,8,16};for(unsigned j=0;j<5;j++)Q[5+j]=G[j];std::sort(Q.begin(),Q.end());
  std::array<unsigned,32> f{};for(unsigned u:Q)++f[u];
  unsigned occ=0,m=0;for(unsigned a:f){occ+=a!=0;m=std::max(m,a);}assert(m<=3&&5<=occ);
  std::array<std::vector<unsigned>,5>L;std::vector<unsigned>B;unsigned n=0;Lin K;
  for(unsigned x=1;x<1024;x++){
   unsigned b=0;for(unsigned j=0;j<10;j++)if(x>>j&1)b^=Q[j];
   if(b)continue;++n;
   const unsigned r=__builtin_popcount(x);assert(r>=2);
   if(r<5)L[r].push_back(x);
   if(K.add(x))B.push_back(x);
  }
  assert(n==31&&B.size()==5);
  std::cout<<id<<' '<<w<<' '<<occ<<' '<<m<<' '<<L[2].size()<<' '<<L[3].size()<<' '<<L[4].size();
  for(unsigned u:Q)std::cout<<' '<<u;
  for(unsigned u:B)std::cout<<' '<<u;
  for(unsigned k=2;k<5;k++)for(unsigned u:L[k])std::cout<<' '<<u;
  std::cout<<'\n';
 }
 std::cerr<<"raw normalized legal tails "<<raw<<" Sym5 representatives "<<all.size()<<" total GL5 code orbits "<<orb.size()<<" cached "<<memo.size()<<'\n';
}
