#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <vector>
using U=uint16_t;using W=uint64_t;using X=__uint128_t;
unsigned ctz(X x){assert(x);return W(x)?__builtin_ctzll(W(x)):64+__builtin_ctzll(W(x>>64));}
unsigned cnt(X x){return __builtin_popcountll(W(x))+__builtin_popcountll(W(x>>64));}
X B(unsigned j){return X(1)<<j;}
struct Lin{std::array<U,10>A{},T{};unsigned r=0;
 bool add(U x,U y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;++r;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<U,U>get(U x)const{U y=0;for(int z=9;z>=0;--z)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
struct Code{
 unsigned id,m,w2,w3,w4;
 std::vector<unsigned> low,V;
 std::array<std::vector<std::pair<unsigned,unsigned>>,7>cons;
 std::array<std::vector<std::array<unsigned,3>>,7> groups;
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 unsigned n;std::cin>>n;std::vector<Code>C(n);assert(n==28);
 for(auto &c:C){
  std::cin>>c.id>>c.m>>c.w2>>c.w3>>c.w4;unsigned r=0;c.V.push_back(0);
  Lin h;for(unsigned i=0;i<7;i++){unsigned a;std::cin>>a;assert(h.add(a));for(unsigned j=0,k=c.V.size();j<k;j++)c.V.push_back(a^c.V[j]);}
  unsigned nu=c.w2+c.w3+c.w4;for(unsigned i=0;i<nu;i++){unsigned a;std::cin>>a;c.low.push_back(a);assert(!h.get(a).first);}
  Lin D;if(c.w2)D.add(c.low[0],1);
  while(D.r<7){
   int best=-1;unsigned choice=0;
   for(unsigned u:c.V)if(D.get(u).first){
    auto E=D;E.add(u);
    int s=0;for(unsigned j=0;j<c.low.size();j++)if(!E.get(c.low[j]).first)s+=(j<c.w2?4:j<c.w2+c.w3?2:1);
    if(s>best){best=s;choice=u;}
   }
   assert(D.add(choice,1u<<D.r));
  }
  for(unsigned j=0;j<c.low.size();j++){
   const unsigned p=D.get(c.low[j]).second;assert(p);
   c.cons[31-__builtin_clz(p)].push_back({p,j<c.w2?0:j<c.w2+c.w3?1:2});
  }
  for(unsigned d=0;d<7;d++){
   std::array<bool,128> h{};
   for(const auto &V:c.cons)for(auto [u,m]:V)if((u>>d)>1)h[u>>d]=true;
   for(unsigned q=1;q<(128u>>(d+1));q++)if(h[2*q]||h[2*q+1])
    c.groups[d].push_back({q,h[2*q]?2*q:0,h[2*q+1]?2*q+1:0});
   std::stable_sort(c.groups[d].begin(),c.groups[d].end(),[](const auto &a,const auto&b){return (a[1]&&a[2])>(b[1]&&b[2]);});
  }
 }
 std::array<X,7> lower{};
 for(unsigned k=0;k<7;k++)for(unsigned i=0;i<128;i++)if(!(i>>k&1))lower[k]|=B(i);
 auto shift=[&](X u,unsigned z)->X{
  for(;z;z&=z-1){const auto k=__builtin_ctz(z);const unsigned t=1u<<k;u=((u&lower[k])<<t)|((u&~lower[k])>>t);}
  return u;
 };
 const W lim=std::getenv("FMM_R7_NODECAP")?std::strtoull(std::getenv("FMM_R7_NODECAP"),nullptr,10):0;
 unsigned i,extra,w,k2;W total=0,passes=0,nn=0,ff=0,phys=0,unknown=0;
 while(std::cin>>i>>extra>>w>>k2){
  std::array<X,3>M{};for(auto &u:M){W a,b;std::cin>>a>>b;u=X(a)|(X(b)<<64);}
  W mask=0,un=0,visit=0;
  for(const auto &c:C){
   if(k2<10-c.m||c.w2>cnt(M[0])||c.w3>cnt(M[1])||c.w4>cnt(M[2]))continue;
   ++total;
   std::array<X,128> F;F.fill(~X(0));
   for(const auto &C:c.cons)for(auto [u,m]:C)F[u]&=M[m];
   W vn=0;bool capped=false;
   auto rec=[&](auto &self,unsigned d,X span,const std::array<X,128>&O)->bool{
    ++vn;if(lim&&vn>lim){capped=true;return false;}
    X can=O[1]&~span;
    if(!can)return false;
    const auto &G=c.groups[d];
    if(G.empty())return true; // Complete injectively along unconstrained complementary directions.
    std::array<X,128>S;S[1]=~X(0);
    for(X k=can;k;k&=k-1){
     const unsigned z=ctz(k);const X n=span|shift(span,z);
     bool ok=true;
     for(auto [r,a,b]:G){
      const X t=(a?O[a]:~X(0))&(b?shift(O[b],z):~X(0))&~n;
      if(!t){ok=false;break;}S[r]=t;
     }
     if(ok&&self(self,d+1,n,S))return true;
     if(capped)return false;
    }
    return false;
   };
   if(rec(rec,0,1,F)){mask|=W(1)<<c.id;++passes;phys+=w;}
   else if(capped){un|=W(1)<<c.id;++unknown;}
   visit+=vn;
  }
  std::cout<<i<<' '<<extra<<' '<<w<<' '<<mask<<' '<<un<<' '<<visit<<'\n';nn+=visit;ff+=!!mask;
 }
 std::cerr<<"tested code rows "<<total<<" passing "<<passes<<" unknown "<<unknown<<" weighted "<<phys<<" passing geometries/augmentations "<<ff<<" exact search nodes "<<nn<<'\n';
}
