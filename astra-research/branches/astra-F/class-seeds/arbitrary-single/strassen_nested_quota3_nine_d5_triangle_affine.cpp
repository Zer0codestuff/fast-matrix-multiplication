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
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=5)return 1;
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

 using MM=std::array<W,7>;
 using Arc=std::pair<Leaf,Leaf>;
 std::map<Arc,MM> triples;
 std::ifstream T(argv[3]);
 while(T>>q[0]>>q[1]>>q[2]>>a>>b>>c>>d){
  unsigned f,g;T>>f>>g;MM M;
  for(W &u:M)T>>u;
  auto A=block(a,b),B=block(c,d),C=block(f,g);
  Leaf X,Y,Z;
  for(unsigned i=0;i<7;i++){X[i]=A[i]^B[i];Y[i]=A[i]^C[i];Z[i]=B[i]^C[i];}
  std::array<Leaf,3> Q{X,Y,Z};std::sort(Q.begin(),Q.end());
  for(auto &z:Q)for(U &y:z){if(!Xs.count(y))return 8;y=Id[y];}
  auto &R=triples[{Q[0],Q[1]}];
  for(unsigned i=0;i<7;i++)R[i]|=M[i]; // safe relaxation across multiple endpoint realizations of one correction line
 }
 std::cerr<<"rank2 relation planes "<<triples.size()<<'\n';
 struct Row{std::array<unsigned,3> uvw;MM ok;};

 std::ifstream O(argv[2]);std::array<unsigned,7> foot;
 unsigned orbit;W total=0,no=0,yes=0;
 std::ifstream R(argv[4]);unsigned span,pairs,lines,two_lines;uint32_t cov;W admitted;
 while(O>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>orbit){
  for(unsigned x:foot){unsigned v;if(!(R>>v)||v!=x)return 9;}
  unsigned row;R>>row>>span>>pairs>>lines>>two_lines>>cov>>admitted;if(row!=orbit)return 10;
  if(span!=1||__builtin_popcount(cov)!=1)return 11;
  Lin H;
  auto embed=[&](unsigned e,unsigned v){unsigned z=0;for(unsigned j=0;j<4;j++)if(C[e]>>j&1)z|=v<<(4*j);return z;};
  for(unsigned e=0;e<7;e++)for(unsigned u=foot[e];u;u&=u-1)H.add(embed(e,__builtin_ctz(u)),1<<H.r);
  if(H.r!=5)return 5;
  std::array<unsigned,7> off{},want{};const unsigned v=__builtin_ctz(cov);
  std::array<const std::vector<std::array<unsigned char,36>>*,7> local;
  std::array<std::vector<W>,7> ins;
  std::vector<unsigned> positions;
  for(unsigned e=0;e<7;e++){
   off[e]=positions.size();unsigned j=0;
   for(unsigned u=foot[e];u;u&=u-1){
    unsigned p=H.encode(embed(e,__builtin_ctz(u)));positions.push_back(p);
    want[e]|=(__builtin_popcount(p&v)&1)<<j++;
   }
   local[e]=&Local(foot[e]);ins[e].resize(M);
   for(unsigned x=0;x<M;x++)for(unsigned g=0;g<36;g++)if((*local[e])[x][g]==want[e])ins[e][x]|=W(1)<<g;
  }
  if(positions.size()!=10)return 6;
  Lin Eval;
  for(unsigned j=0;j<5;j++){
   unsigned x=0;for(unsigned i=0;i<positions.size();i++)x|=(positions[i]>>j&1)<<i;
   if(!Eval.add(x,1<<j))return 7;
  }
  auto resid=[&](unsigned x){for(int j=9;j>=0;j--)if(x>>j&1)x^=Eval.P[j];return x;};
  W within=0,viable=0;
  bool hit=false;
  for(const auto &[z,Mask]:triples){
   auto [A,B]=z;Leaf C;
   for(unsigned e=0;e<7;e++){U u=Blocks[A[e]]^Blocks[B[e]];if(!Xs.count(u))return 15;C[e]=Id[u];}
   std::array<Leaf,3>D{A,B,C};
   for(unsigned i=0;i<3;i++){
    const auto &U=D[i],&V=D[(i+1)%3];std::array<W,7>L;
    bool ok=true;for(unsigned e=0;e<7;e++){L[e]=Mask[e]&ins[e][U[e]];if(!L[e]){ok=false;break;}}
    if(!ok)continue;
    ++within;unsigned x=0;bool var=false;
    for(unsigned e=0;e<7;e++){
     unsigned p=255;
     for(W w=L[e];w;w&=w-1){
      unsigned q=(*local[e])[V[e]][__builtin_ctzll(w)];if(q==255)return 16;
      if(p==255){p=q;x|=p<<off[e];}
      else if(resid((p^q)<<off[e]))var=true;
     }
    }
    if(var||resid(x)){++viable;hit=true;}
   }
  }
  total+=orbit;if(hit)yes+=orbit;else no+=orbit;
  for(unsigned e:foot)std::cout<<e<<' ';
  std::cout<<orbit<<' '<<within<<' '<<viable<<' '<<hit<<'\n'<<std::flush;
 }
 std::cerr<<"footprints "<<total<<" no triangle "<<no<<" allowed triangle "<<yes<<'\n';
}
