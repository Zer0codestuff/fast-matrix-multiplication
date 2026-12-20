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
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=3)return 1;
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
 std::ifstream I(argv[1]);unsigned a,b,c,d;std::array<W,3>q;std::set<Leaf>S;
 while(I>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){auto X=block(a,b),Y=block(c,d);for(unsigned i=0;i<7;i++)X[i]^=Y[i];S.insert(X);}
 std::set<U>Xs;for(auto u:S)for(U x:u)Xs.insert(x);std::array<U,65536>Id{};
 std::vector<U> Blocks(Xs.begin(),Xs.end());
 for(unsigned t=0;t<Blocks.size();t++)Id[Blocks[t]]=t;
 std::vector<Leaf> atlas;atlas.reserve(S.size());
 for(auto x:S){for(U &y:x)y=Id[y];atlas.push_back(x);}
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

 std::ifstream O(argv[2]);std::array<unsigned,7> foot;
 unsigned orbit;W total=0;std::array<W,6>hist{};
 struct Aff{unsigned base=0;Lin S;unsigned count=0;void add(unsigned x){if(!count)base=x;else S.add(base^x);++count;}};
 while(O>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>orbit){
  Lin H;
  auto embed=[&](unsigned e,unsigned v){unsigned z=0;for(unsigned j=0;j<4;j++)if(C[e]>>j&1)z|=v<<(4*j);return z;};
  for(unsigned e=0;e<7;e++)for(unsigned u=foot[e];u;u&=u-1)H.add(embed(e,__builtin_ctz(u)),1<<H.r);
  if(H.r!=5)return 5;
  std::array<std::vector<W>,7> cache;std::array<unsigned,7> off;
  std::vector<unsigned> positions;
  for(unsigned e=0;e<7;e++){
   if(__builtin_popcount(foot[e])>6)return 7;
   off[e]=positions.size();
   for(unsigned u=foot[e];u;u&=u-1)positions.push_back(H.encode(embed(e,__builtin_ctz(u))));
   const auto& R=Local(foot[e]);cache[e].resize(M);
   for(unsigned j=0;j<M;j++)for(unsigned g=0;g<36;g++)if(R[j][g]!=255)cache[e][j]|=W(1)<<R[j][g];
  }
  if(positions.size()!=10)return 6;
  Lin Eval;
  for(unsigned j=0;j<5;j++){
   unsigned x=0;for(unsigned i=0;i<positions.size();i++)x|=(positions[i]>>j&1)<<i;
   if(!Eval.add(x))return 8;
  }

  using Gauge=std::array<W,7>;
  using Item=std::pair<unsigned,Gauge>;
  auto residue=[&](unsigned x){for(int e=9;e>=0;e--)if(x>>e&1)x^=Eval.P[e];return x;};
  std::array<bool,1024> forbidden{};
  for(unsigned j=0;j<10;j++)forbidden[residue(1<<j)]=true;
  if(forbidden[0])continue;
  std::array<std::array<std::vector<std::pair<unsigned,W>>,856>,7> raw;
  if(M!=856)return 13;
  for(unsigned e=0;e<7;e++){
   const auto& R=Local(foot[e]);
   for(unsigned x=0;x<M;x++){
    std::array<W,128>Q{};for(unsigned g=0;g<36;g++){unsigned p=R[x][g];if(p!=255)Q[p]|=W(1)<<g;}
    for(unsigned p=0;p<128;p++)if(Q[p])raw[e][x].emplace_back(p<<off[e],Q[p]);
   }
  }
  std::array<Lin,1024> max0;
  auto rec=[&](const std::array<std::vector<std::pair<unsigned,W>>,7>& D, auto &&final){
   Gauge Y;
   auto f=[&](auto &self,unsigned e,unsigned p)->void{
    if(e==7){final(p,Y);return;}
    for(auto [q,h]:D[e]){Y[e]=h;self(self,e+1,p|q);}
   };f(f,0,0);
  };
  auto collect=[&](auto &&final){
   for(auto A:atlas){
    std::array<std::vector<std::pair<unsigned,W>>,7>D;
    for(unsigned e=0;e<7;e++){D[e]=raw[e][A[e]];if(D[e].empty())break;}
    rec(D,final);
   }
  };
  collect([&](unsigned p,const Gauge&Q){if(p&&!forbidden[residue(p)])max0[residue(p)].add(p);});
  if(max0[0].r!=1)return 14;
  unsigned v=0;for(auto u:max0[0].P)if(u)v=u;
  std::array<std::set<Item>,1024> boxes;
  collect([&](unsigned p,const Gauge&Q){
   auto c=residue(p);
   if(p&&!forbidden[c]&&(!c||max0[c].r>=2))boxes[c].insert({p,Q});
  });
  unsigned upper=0;W visited=0,nbox=0;
  for(unsigned c=1;c<1024;c++)if(!boxes[c].empty()){
   std::vector<Item> Q(boxes[c].begin(),boxes[c].end());
   Q.insert(Q.end(),boxes[0].begin(),boxes[0].end());nbox+=Q.size();
   std::vector<unsigned> all(Q.size());for(unsigned i=0;i<all.size();i++)all[i]=i;
   auto search=[&](auto &self,const std::vector<unsigned> &A,unsigned leaves)->void{
    ++visited;Lin S;for(auto u:A)S.add(Q[u].first);
    if(S.r<=upper||upper>=4)return;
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
   if(upper>=4)break;
  }
  hist[upper]+=orbit;total+=orbit;
  for(unsigned u:foot)std::cout<<u<<' ';
  std::cout<<orbit<<' '<<upper<<' '<<nbox<<' '<<visited<<'\n'<<std::flush;
 }
 std::cerr<<"footprints "<<total<<" joint pair rank capped at four";
 for(unsigned i=0;i<6;i++)std::cerr<<' '<<i<<':'<<hist[i];
 std::cerr<<'\n';
}
