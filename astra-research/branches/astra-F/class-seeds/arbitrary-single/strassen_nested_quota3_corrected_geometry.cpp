#include <array>
#include <vector>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <algorithm>
using U=uint16_t;using W=uint64_t;
struct Lin {std::array<U,16> B{};unsigned r=0;
 void add(U x){while(x){const unsigned t=31-__builtin_clz(x);if(!B[t]){B[t]=x;++r;return;}x^=B[t];}}
};
struct Opt{unsigned m,k;bool canon;std::vector<U> v;};
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 const bool rect=argc>1&&argv[1][0]!='0',colo=argc<3||argv[2][0]!='0';
 unsigned d,s,nr,nt;std::cin>>d>>s>>nr>>nt;
 std::array<unsigned,7> C;for(auto &u:C)std::cin>>u;
 std::vector<std::array<unsigned,4>> R(nr);for(auto &v:R)for(auto &x:v)std::cin>>x;
 std::array<std::vector<std::pair<unsigned,bool>>,5> O;
 for(auto &X:O){unsigned n;std::cin>>n;while(n--){unsigned a,b;std::cin>>a>>b;X.push_back({a,b!=0});}}
 std::array<std::array<std::vector<Opt>,5>,7>T;
 for(unsigned e=0;e<7;e++)for(unsigned i=0;i<5;i++)for(auto [m,c]:O[i]){
  Opt z{m,unsigned(__builtin_popcount(m)),c,{}};for(auto x=m;x;x&=x-1){
   U q=0;for(auto w=C[e];w;w&=w-1)q|=__builtin_ctz(x)<<(4*__builtin_ctz(w));
   z.v.push_back(q);
  }T[e][i].push_back(z);
 }
 W total=0,rcut=0,ccut=0,surv=0;constexpr std::array<unsigned,5>cap{0,1,3,5,7};
 while(nt--){
  unsigned b;std::array<unsigned,7>E;std::cin>>b;for(auto &x:E)std::cin>>x;
  std::array<unsigned,7>P{0,1,2,3,4,5,6};std::stable_sort(P.begin(),P.end(),[&](unsigned a,unsigned b){return E[a]>E[b];});
  std::array<unsigned,8>M{};for(int u=6;u>=0;--u)M[u]=M[u+1]+cap[E[P[u]]];
  std::array<unsigned,7> f{};std::vector<U> D;W ctr=0,cut=0,cc=0;
  auto go=[&](auto &self,unsigned pi,unsigned cnt,Lin A)->void{
   if(cnt>s||cnt+M[pi]<s)return;
   if(pi==7){
    if(A.r!=d)return;
    ++total;++ctr;
    if(rect)for(const auto &[i,j,k,m]:R)if(__builtin_popcount(f[i]&m)+__builtin_popcount(f[j]&m)+__builtin_popcount(f[k]&m)>=8){++rcut;++cut;return;}
    if(colo)for(unsigned j=0;j<D.size();j++){
     Lin B;for(unsigned y=0;y<D.size();y++)if(y!=j)B.add(D[y]);if(B.r!=d){++ccut;++cc;return;}
    }
    for(auto x:f)std::cout<<x<<' ';std::cout<<'\n';++surv;return;
   }
   const unsigned e=P[pi];
   for(const auto &z:T[e][E[e]]){
    if((!pi&&!z.canon)||cnt+z.k>s||cnt+z.k+M[pi+1]<s)continue;
    auto B=A;for(U y:z.v)B.add(y);if(B.r>d)continue;
    f[e]=z.m;const auto n=D.size();D.insert(D.end(),z.v.begin(),z.v.end());
    self(self,pi+1,cnt+z.k,B);
    D.resize(n);
   }
  };
  go(go,0,0,{});
  std::cerr<<b<<' ';for(auto x:E)std::cerr<<x;std::cerr<<" normalized "<<ctr<<" rectangle "<<cut<<" coloop "<<cc<<'\n';
 }
 std::cerr<<"normalized total "<<total<<" rectangle "<<rcut<<" coloop "<<ccut<<" remaining "<<surv<<'\n';
}
