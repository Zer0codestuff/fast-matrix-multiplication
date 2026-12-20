// Exact 5D code embedding into safely upper-bounded low-matrix-rank covariance sets.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
struct Lin {
 std::array<unsigned,9>P{},C{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!P[t]){P[t]=x;C[t]=y;++r;return true;}x^=P[t];y^=C[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=8;z>=0;z--)if(x>>z&1){x^=P[z];y^=C[z];}return {x,y};}
};
struct Code{
 unsigned id,m,tri,w2,w3,n;
 std::vector<unsigned> U,low,basis;
 std::array<std::vector<std::pair<unsigned,unsigned>>,5> constraints;
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);unsigned n;
 std::cin>>n;
 std::vector<Code>S(n);
 for(auto &X:S){
  std::cin>>X.id>>X.m>>X.tri>>X.w2>>X.w3>>X.n;
  X.U={0};
  for(unsigned j=0;j<5;j++){unsigned u;std::cin>>u;auto A=X.U;for(auto v:A)X.U.push_back(u^v);}
  for(unsigned j=0;j<X.n;j++){unsigned u;std::cin>>u;X.low.push_back(u);}
  Lin D;
  if(X.w2){X.basis.push_back(X.low[0]);D.add(X.low[0],1);}
  while(D.r<5){
   int best=-1;unsigned choice=0;
   for(unsigned u:X.U)if(D.get(u).first){
    Lin E=D;E.add(u);
    unsigned n=0;for(unsigned v:X.low)if(!E.get(v).first)++n;
    if(int(n)>best){best=n;choice=u;}
   }
   X.basis.push_back(choice);D.add(choice,1<<D.r);
  }
  for(unsigned j=0;j<X.low.size();j++){
   const unsigned x=D.get(X.low[j]).second;
   X.constraints[31-__builtin_clz(x)].emplace_back(x,j<X.w2?2:j<X.w2+X.w3?3:4);
  }
 }
 unsigned i,w,l,tri;uint32_t A,B;uint64_t total=0,yes=0,node=0,nfull=0;
 using GM=std::array<uint64_t,7>;
 using LM=std::array<std::array<std::array<std::array<uint32_t,2>,36>,36>,36>;
 const std::array<std::array<unsigned,2>,3> line={{{1,5},{2,3},{4,6}}};
 while(std::cin>>i>>w>>A>>B>>l>>tri){
  unsigned n,m,b;std::cin>>n;
  std::vector<unsigned> selected(n);for(unsigned &x:selected)std::cin>>x;
  std::cin>>m>>b;GM base;for(auto &u:base)std::cin>>u;
  std::vector<GM> G(m);for(auto &g:G)for(auto &u:g)std::cin>>u;
  std::array<LM,3> forbid{};
  for(unsigned j=0;j<b;j++){
   unsigned r,u,a,g,b,h,c,k;std::cin>>r>>u>>a>>g>>b>>h>>c>>k;
   assert(a==0&&u&&u<32&&r>=3&&r<=4&&g<36&&h<36&&k<36);
   unsigned t=0;while(line[t]!=std::array<unsigned,2>{b,c}){++t;assert(t<3);}
   forbid[t][g][h][k][r-3]|=1u<<u;
  }
  auto gauge=[&](uint32_t r3,uint32_t r4,const GM&G)->bool{
   for(uint64_t u=G[0];u;u&=u-1){
    const auto g=__builtin_ctzll(u);bool valid=true;
    for(unsigned e=0;e<3;e++){
     bool some=false;
     for(uint64_t v=G[line[e][0]];v&&!some;v&=v-1)
      for(uint64_t w=G[line[e][1]];w&&!some;w&=w-1){
        const auto &h=forbid[e][g][__builtin_ctzll(v)][__builtin_ctzll(w)];
        some=!(h[0]&r3)&&!(h[1]&r4);
      }
     if(!some){valid=false;break;}
    }
    if(valid)return true;
   }
   return false;
  };
  unsigned cases=0,possible=0;
  for(const auto &X:S){
   if(std::find(selected.begin(),selected.end(),X.id)==selected.end())continue;
   if(X.tri&&!tri)continue;
   ++cases;
   std::array<unsigned,32> dict{};
   auto rec=[&](auto &self,unsigned d,uint32_t span)->bool{
    ++node;if(d==5){
     ++nfull;
     uint32_t m3=0,m4=0;
     for(const auto &D:X.constraints)for(auto [v,k]:D){if(k==3)m3|=1u<<dict[v];else if(k==4)m4|=1u<<dict[v];}
     if(X.w2){for(const auto&g:G)if(gauge(m3,m4,g))return true;return false;}
     return gauge(m3,m4,base);
    }
    const unsigned e=1<<d;
    uint32_t can=~span;
    for(auto [q,k]:X.constraints[d])if(q==e)can&=k==2?(1u<<l):k==3?A:B;
    for(uint32_t s=can;s;s&=s-1){
     const unsigned z=__builtin_ctz(s);
     bool ok=true;
     for(auto [q,k]:X.constraints[d]){
      const unsigned p=dict[q^e]^z;
      if(k==2?p!=l:!( (k==3?A:B)>>p&1)){ok=false;break;}
     }
     if(!ok)continue;
     uint32_t next=span;
     for(unsigned j=0;j<e;j++){dict[e+j]=dict[j]^z;next|=1u<<dict[e+j];}
     if(self(self,d+1,next))return true;
    }
    return false;
   };
   const bool hit=rec(rec,0,1);
   std::cout<<i<<' '<<w<<' '<<X.id<<' '<<X.m<<' '<<hit<<'\n';
   possible+=hit;total+=w;yes+=w*hit;
  }
  std::cerr<<i<<" footprint weight "<<w<<" codes "<<cases<<" possible "<<possible<<'\n';
 }
 std::cerr<<"weighted code-geometry pairs "<<total<<" possible "<<yes<<" search nodes "<<node<<" full maps "<<nfull<<'\n';
}
