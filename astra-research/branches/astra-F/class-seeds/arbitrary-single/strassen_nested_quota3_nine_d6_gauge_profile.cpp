#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using W=uint64_t;
using Mask=std::array<W,7>;
using Line=std::array<unsigned,3>;
struct Lin{
 std::array<unsigned,9> M{},N{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!M[t]){M[t]=x;N[t]=y;r++;return true;}x^=M[t];y^=N[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=8;z>=0;z--)if(x>>z&1){x^=M[z];y^=N[z];}return {x,y};}
};
bool good(const Mask& a){return std::all_of(a.begin(),a.end(),[](auto u){return u!=0;});}
Mask join(Mask A,const Mask& B){for(unsigned e=0;e<7;e++)A[e]&=B[e];return A;}
struct Code{
 unsigned id,w2,w3,nline;
 std::vector<unsigned> low;
 std::array<std::vector<std::pair<unsigned,unsigned>>,6> words;
 std::array<std::vector<Line>,6> tris;
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 unsigned n;std::cin>>n;
 std::vector<Mask> Q(n);
 for(auto &q:Q)for(auto &u:q){std::cin>>u;assert(u<=3);}
 std::cin>>n;
 std::map<unsigned,Code> C;
 for(unsigned j=0;j<n;j++){
  Code a;std::cin>>a.id>>a.w2>>a.w3>>a.nline;
  std::vector<unsigned> U{0};
  for(unsigned i=0;i<6;i++){unsigned u;std::cin>>u;auto V=U;for(unsigned v:V)U.push_back(u^v);}
  a.low.resize(a.w2+a.w3);for(auto &x:a.low)std::cin>>x;
  Lin B;
  while(B.r<6){
   unsigned best=0;int b=-1;
   for(unsigned u:U)if(B.get(u).first){
    Lin E=B;E.add(u);
    int s=0;for(unsigned i=0;i<a.low.size();i++)if(!E.get(a.low[i]).first)s+=(i<a.w2?3:1);
    if(s>b){b=s;best=u;}
   }
   assert(best&&B.add(best,1<<B.r));
  }
  for(unsigned i=0;i<a.low.size();i++){
   auto [r,v]=B.get(a.low[i]);assert(!r&&v);
   a.words[31-__builtin_clz(v)].emplace_back(v,i<a.w2?2:3);
  }
  for(unsigned i=0;i<a.nline;i++){
   Line t;unsigned z=0;
   for(auto &v:t){std::cin>>v;auto [r,u]=B.get(v);assert(!r&&u);v=u;z|=u;}
   a.tris[31-__builtin_clz(z)].push_back(t);
  }
  assert(C.emplace(a.id,a).second);
 }
 uint64_t nodes=0,gnodes=0,complete=0,wpass=0,wtot=0;
 std::cin>>n;
 for(unsigned ix=0;ix<n;ix++){
  unsigned geom,w,nl,np,nc;W A3;
  std::cin>>geom>>w>>A3>>nl>>np>>nc;
  std::vector<unsigned> cases(nc);for(unsigned &u:cases)std::cin>>u;
  std::map<Line,Mask> L;
  for(unsigned i=0;i<nl;i++){Line t;Mask a;for(auto &u:t)std::cin>>u;for(auto &u:a)std::cin>>u;L.emplace(t,a);}
  std::array<Mask,64> P{};
  W A2=0;
  for(unsigned i=0;i<np;i++){unsigned j;std::cin>>j;for(auto &u:P[j])std::cin>>u;A2|=W(1)<<j;}
  std::array<std::array<std::array<W,4>,64>,7> R{};
  Mask initial;
  for(unsigned e=0;e<7;e++){
   std::cin>>initial[e];
   for(unsigned v=1;v<64;v++)for(W &u:R[e][v])std::cin>>u;
  }
  auto one=[&](Mask a,unsigned v){
   Mask M{};
   for(const auto& q:Q){
    Mask g;for(unsigned e=0;e<7;e++)g[e]=a[e]&R[e][v][q[e]];
    if(good(g))for(unsigned e=0;e<7;e++)M[e]|=g[e];
   }
   return M;
  };
  auto gdfs=[&](auto &self,Mask G,const std::vector<unsigned>& wl)->bool{
   ++gnodes;
   for(;;){
    auto before=G;
    for(unsigned v:wl){G=one(G,v);if(!good(G))return false;}
    if(G==before)break;
   }
   unsigned e0=7;std::map<W,W> split;
   for(unsigned e=0;e<7;e++)if(__builtin_popcountll(G[e])>1){
    std::map<W,W> B;
    for(W a=G[e];a;a&=a-1){
     const W g=a&-a;
     W s=0;assert(wl.size()<=21);
     for(const auto v:wl){
      unsigned r=0;while(r<4&&!(R[e][v][r]&g))r++;s=(s<<3)|r;
     }
     B[s]|=g;
    }
    if(B.size()>=2&&(e0==7||B.size()<split.size())){e0=e;split=std::move(B);}
   }
   if(e0==7)return true;
   for(auto [s,g]:split){Mask H=G;H[e0]=g;if(self(self,H,wl))return true;}
   return false;
  };
  for(unsigned cid:cases){
   const auto &X=C.at(cid);std::array<unsigned,64> dict{};
   std::vector<unsigned> hits;
   auto rec=[&](auto &self,unsigned d,W span,const Mask& G)->bool{
    ++nodes;if(d==6){++complete;return gdfs(gdfs,G,hits);}
    const unsigned e=1<<d;
    W can=~span;
    for(auto [v,k]:X.words[d])if(e==v)can&=k==2?A2:A3;
    for(W S=can;S;S&=S-1){
     const unsigned z=__builtin_ctzll(S);
     auto a=G;bool ok=true;const auto older=hits.size();
     for(auto [q,k]:X.words[d]){
      const auto v=dict[q^e]^z;
      if(k==2){a=join(a,P[v]);if(!good(a)){ok=false;break;}}
      else{a=one(a,v);if(!good(a)){ok=false;break;}hits.push_back(v);}
     }
     if(ok)for(const auto&t:X.tris[d]){
      Line q;for(unsigned j=0;j<3;j++)q[j]=dict[t[j]&(e-1)]^((t[j]&e)?z:0);
      std::sort(q.begin(),q.end());auto b=L.find(q);
      if(b==L.end()){ok=false;break;}
      a=join(a,b->second);if(!good(a)){ok=false;break;}
     }
     if(ok){
      W span1=span;
      for(unsigned j=0;j<e;j++){dict[e+j]=dict[j]^z;span1|=W(1)<<dict[e+j];}
      if(self(self,d+1,span1,a))return true;
     }
     hits.resize(older);
    }
    return false;
   };
   const auto z=rec(rec,0,1,initial);
   wtot+=w;wpass+=w*z;
   std::cout<<geom<<' '<<cid<<' '<<w<<' '<<z<<'\n'<<std::flush;
  }
 }
 std::cerr<<"weighted "<<wtot<<" surviving "<<wpass<<" embedding nodes "<<nodes<<" full embeddings "<<complete<<" gauge nodes "<<gnodes<<'\n';
}
