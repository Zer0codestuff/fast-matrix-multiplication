// Exact 6D code embedding into safely upper-bounded low-matrix-rank covariance sets.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
struct Lin {
 std::array<unsigned,10>P{},C{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);assert(t<P.size());if(!P[t]){P[t]=x;C[t]=y;++r;return true;}x^=P[t];y^=C[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=9;z>=0;z--)if(x>>z&1){x^=P[z];y^=C[z];}return {x,y};}
};
struct Code{
 unsigned id,m,tri,w2,w3,n;
 std::vector<unsigned> U,low,basis,clow;
 std::array<std::vector<std::array<unsigned,3>>,6> constraints;
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);unsigned n;
 std::cin>>n;
 std::vector<Code>S(n);
 for(auto &X:S){
  std::cin>>X.id>>X.m>>X.tri>>X.w2>>X.w3>>X.n;
  X.U={0};
  for(unsigned j=0;j<6;j++){unsigned u;std::cin>>u;auto A=X.U;for(auto v:A)X.U.push_back(u^v);}
  for(unsigned j=0;j<X.n;j++){unsigned u;std::cin>>u;X.low.push_back(u);}
  Lin D;
  if(X.w2){X.basis.push_back(X.low[0]);D.add(X.low[0],1);}
  while(D.r<6){
   int best=-1;unsigned choice=0;
   for(unsigned u:X.U)if(D.get(u).first){
    Lin E=D;E.add(u);
    unsigned n=0;for(unsigned v:X.low)if(!E.get(v).first)++n;
    if(int(n)>best){best=n;choice=u;}
   }
   X.basis.push_back(choice);assert(D.add(choice,1<<D.r));
  }
  for(unsigned j=0;j<X.low.size();j++){
   const auto [residual,x]=D.get(X.low[j]);assert(!residual&&x&&x<64);
   X.clow.push_back(x);X.constraints[31-__builtin_clz(x)].push_back({x,j<X.w2?2u:j<X.w2+X.w3?3u:4u,j});
  }
 }
 unsigned i,w;uint64_t A,B,L;uint64_t total=0,yes=0,node=0;
 while(std::cin>>i>>w>>A>>B>>L){
  unsigned nn;std::cin>>nn;std::vector<bool> ok(S.size());while(nn--){unsigned c;std::cin>>c;assert(c<ok.size());ok[c]=true;}
  uint64_t one;std::cin>>one;unsigned np;std::cin>>np;std::array<uint64_t,64> two{};
  while(np--){unsigned p,t;std::cin>>p>>t;assert(p<t&&t<64&&p);two[p]|=uint64_t(1)<<t;two[t]|=uint64_t(1)<<p;}
  unsigned cases=0,possible=0;
  for(const auto &X:S){
   if(!ok[X.id])continue;
   assert(X.w2<=2);
   if(X.w2&&!one)continue;
   if(X.w2==2&&std::none_of(two.begin(),two.end(),[](uint64_t z){return z;}))continue;
   if(X.w2>__builtin_popcountll(L) || X.w3>__builtin_popcountll(A)||X.n-X.w2-X.w3>__builtin_popcountll(B))continue;
   Lin Z;
   for(uint64_t u=L;u;u&=u-1)Z.add(__builtin_ctzll(u)); 
   if(Z.r<10-X.m)continue;
   ++cases;
   std::array<unsigned,64> dict{};uint64_t sol=0;
   auto rec=[&](auto &self,unsigned d,uint64_t span,unsigned first,unsigned second)->bool{
    ++node;if(d==6){
     ++sol;
     std::cout<<i<<' '<<X.id;
     for(unsigned j:X.clow)std::cout<<' '<<dict[j];
     std::cout<<'\n';
     return false;
    }
    const unsigned e=1<<d;
    uint64_t can=~span;
    for(auto [q,k,j]:X.constraints[d])if(q==e)can&=k==2?(L&one):k==3?A:B;
    for(uint64_t s=can;s;s&=s-1){
     const unsigned z=__builtin_ctzll(s);
     bool ok=true;unsigned f=first,t=second;
     for(auto [q,k,j]:X.constraints[d]){
      const unsigned p=dict[q^e]^z;
      if(k==2?!((L&one)>>p&1):!((k==3?A:B)>>p&1)){ok=false;break;}
      if(k==2){if(j==0)f=p;else {assert(j==1);t=p;}}
      if(f&&t&&!(two[f]>>t&1)){ok=false;break;}
     }
     if(!ok)continue;
     uint64_t next=span;
     for(unsigned j=0;j<e;j++){dict[e+j]=dict[j]^z;next|=uint64_t(1)<<dict[e+j];}
     if(self(self,d+1,next,f,t))return true;
    }
    return false;
   };
   rec(rec,0,1,0,0);const bool hit=sol;
   if(sol)std::cerr<<"maps "<<i<<' '<<X.id<<' '<<sol<<'\n';
   possible+=hit;total+=w;yes+=w*hit;
  }
  std::cerr<<i<<" footprint weight "<<w<<" codes "<<cases<<" possible "<<possible<<'\n';
 }
 std::cerr<<"weighted code-geometry pairs "<<total<<" possible "<<yes<<" search nodes "<<node<<'\n';
}
