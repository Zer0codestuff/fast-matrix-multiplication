// Exact relaxed-gauge rank-two correction incidence atlas for dimension-five nine-slot footprints.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using U=uint16_t;using W=uint64_t;
using Leaf=std::array<U,7>;
struct Pt{unsigned a,b,c;};
std::array<std::array<unsigned,16>,16>D;
std::array<std::array<Pt,7>,36> G;
std::array<unsigned,7>C;
std::array<W,65536>members{};
std::array<std::array<unsigned char,65536>,36> coords{};
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
Leaf block(unsigned a,unsigned b){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned w=D[(a>>(4*i))&15][(b>>(4*j))&15];while(w){unsigned k=__builtin_ctz(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
struct Lin{
 std::array<unsigned,16>P{},coord{};
 unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!P[t]){P[t]=x;coord[t]=y;++r;return true;}x^=P[t];y^=coord[t];}return false;}
 unsigned encode(unsigned x) const{unsigned y=0;while(x){const unsigned t=31-__builtin_clz(x);if(!P[t])std::abort();x^=P[t];y^=coord[t];}return y;}
};
struct Loc{
 unsigned Pattern=0;
 std::vector<unsigned> sels;
 std::array<unsigned char,36> remap{};
 std::vector<std::vector<unsigned>> choices; // distinct target patterns, indexed by blocks later
};
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=4)return 1;
 Lin Out;
 for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;C[i]=c;if(!Out.add(mat(a,b),1<<i))return 2;}
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  unsigned y=0,x=mat(a,b);for(int j=15;j>=0;j--)if((x>>j&1)&&Out.P[j]){x^=Out.P[j];y^=Out.coord[j];}D[a][b]=y;
 }
 unsigned n;std::cin>>n;if(n!=36)return 3;
 for(unsigned i=0;i<n;i++){
  std::array<U,7>B;for(unsigned j=0;j<7;j++){auto&t=G[i][j];std::cin>>t.a>>t.b>>t.c;B[j]=mat(t.a,t.b);}
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=B[j];if(members[x]>>i&1)return 4;members[x]|=W(1)<<i;coords[i][x]=q;}
 }
 struct Pair{std::array<W,3> q; Leaf X,Y;std::array<unsigned,4> F;};
 std::ifstream A(argv[1]);unsigned a,b,c,d;std::array<W,3>q;std::vector<Pair> Pairs;std::set<U> Xs;
 while(A>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){auto X=block(a,b),Y=block(c,d);for(unsigned i=0;i<7;i++)Y[i]^=X[i];Pairs.push_back({q,X,Y,{a,b,c,d}});for(U y:Y)Xs.insert(y);}
 std::array<U,65536>Id{};
 std::vector<U> Blocks(Xs.begin(),Xs.end());
 for(unsigned t=0;t<Blocks.size();t++)Id[Blocks[t]]=t;
 for(auto &P:Pairs)for(U &u:P.Y)u=Id[u];
 std::map<unsigned,std::vector<std::array<unsigned char,36>>> incidence;
 const size_t M=Blocks.size();
 auto Local=[&](unsigned mask)->const std::vector<std::array<unsigned char,36>>&{
  if(auto p=incidence.find(mask);p!=incidence.end())return p->second;
  std::vector<std::array<unsigned char,36>> data(M);
  for(auto &u:data)u.fill(255);
  std::array<std::array<unsigned char,128>,36>compress;
  for(unsigned g=0;g<36;g++){
   std::vector<unsigned> l;
   for(unsigned u=mask;u;u&=u-1){const auto t=__builtin_ctz(u);unsigned j=0;while(j<7&&G[g][j].c!=t)++j;l.push_back(j);}
   if(std::find(l.begin(),l.end(),7)!=l.end())continue;
   for(unsigned q=0;q<128;q++){
    unsigned p=0;for(unsigned k=0;k<l.size();k++)p|=((q>>l[k])&1)<<k;
    compress[g][q]=p;
   }
   for(unsigned j=0;j<M;j++)if(members[Blocks[j]]>>g&1)data[j][g]=compress[g][coords[g][Blocks[j]]];
  }
  return incidence.emplace(mask,std::move(data)).first->second;
 };
 std::ifstream O(argv[2]), T(argv[3]);std::array<unsigned,7> foot;
 unsigned orbit;W total=0;std::array<W,6>hist{};
 while(O>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>orbit){
  for(unsigned u:foot){unsigned v;if(!(T>>v)||u!=v)return 6;}
  unsigned w,span,nd,tl,tt;uint32_t cv;W cnt;
  if(!(T>>w>>span>>nd>>tl>>tt>>cv>>cnt)||w!=orbit)return 7;
  if(span<4)continue;
  Lin H;
  auto embed=[&](unsigned e,unsigned v){unsigned z=0;for(unsigned j=0;j<4;j++)if(C[e]>>j&1)z|=v<<(4*j);return z;};
  for(unsigned e=0;e<7;e++)for(unsigned u=foot[e];u;u&=u-1)H.add(embed(e,__builtin_ctz(u)),1<<H.r);
  if(H.r!=5)return 5;
  std::array<std::vector<uint32_t>,7> cache;
  for(unsigned e=0;e<7;e++){
   std::vector<unsigned> pos;
   for(unsigned u=foot[e];u;u&=u-1)pos.push_back(H.encode(embed(e,__builtin_ctz(u))));
   std::array<uint32_t,128>B{};
   for(unsigned l=1;l<32;l++){unsigned p=0;for(unsigned j=0;j<pos.size();j++)p|=(__builtin_popcount(pos[j]&l)&1)<<j;B[p]|=1u<<l;}
   const auto& R=Local(foot[e]);
   cache[e].resize(M);
   for(unsigned j=0;j<M;j++)for(unsigned g=0;g<36;g++)if(R[j][g]!=255)cache[e][j]|=B[R[j][g]];
  }


  using MM=std::array<W,7>;
  using T=std::pair<unsigned,MM>;
  std::set<T> seen;
  for(const auto&A:Pairs){
   uint32_t y=cache[0][A.Y[0]];
   for(unsigned i=1;i<7&&y;i++)y&=cache[i][A.Y[i]];
   for(;y;y&=y-1){
    const unsigned v=__builtin_ctz(y);MM ok;
    for(unsigned e=0;e<7;e++){
     unsigned p=0,j=0;for(unsigned r=foot[e];r;r&=r-1){
      unsigned q=H.encode(embed(e,__builtin_ctz(r)));p|=(__builtin_popcount(q&v)&1)<<j++;
     }
     ok[e]=0;const auto& K=Local(foot[e])[A.Y[e]];
     for(unsigned j=0;j<36;j++)if(K[j]==p)ok[e]|=W(1)<<j;
    }
    seen.emplace(v,ok);
   }
  }
  std::vector<T> Q(seen.begin(),seen.end());
  std::vector<unsigned> all(Q.size());for(unsigned i=0;i<all.size();i++)all[i]=i;
  W visited=0;unsigned upper=0;
  auto search=[&](auto &self,const std::vector<unsigned> &A,unsigned leaves)->void{
   ++visited;Lin S;for(auto u:A)S.add(Q[u].first);
   if(S.r<=upper)return;
   if(!leaves){upper=S.r;return;}
   unsigned pivot=7;W metric=~W(0);
   for(unsigned e=0;e<7;e++)if(leaves>>e&1){
    W cnt=0,any=0;
    for(auto u:A){W h=Q[u].second[e];cnt+=__builtin_popcountll(h);any|=h;}
    W z=cnt*64+__builtin_popcountll(any);
    if(z<metric){pivot=e;metric=z;}
   }
   std::map<std::vector<unsigned>,W> choices;
   for(unsigned t=0;t<36;t++){
    std::vector<unsigned> B;Lin S;for(auto u:A)if(Q[u].second[pivot]>>t&1){B.push_back(u);S.add(Q[u].first);}
    if(S.r>upper)choices.emplace(std::move(B),S.r);
   }
   for(auto &[B,rank]:choices)if(rank>upper)self(self,B,leaves^(1<<pivot));
  };
  search(search,all,127);
  for(unsigned u:foot)std::cout<<u<<' ';
  std::cout<<orbit<<' '<<span<<' '<<upper<<' '<<Q.size()<<' '<<visited<<'\n'<<std::flush;
 }
}
