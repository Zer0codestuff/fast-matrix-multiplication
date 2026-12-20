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

 using MM=std::array<W,7>;
 using Label=std::array<W,3>;
 struct Pair {std::array<unsigned,4> f;Label q;Leaf B,X;};
 std::vector<Pair>P;
 std::ifstream P0(argv[1]);
 while(P0>>a>>b>>c>>d>>q[0]>>q[1]>>q[2]){
  auto x=block(a,b),y=block(c,d);auto z=x;
  for(unsigned e=0;e<7;e++){z[e]^=y[e];assert(Xs.count(z[e]));z[e]=Id[z[e]];}
  P.push_back({{a,b,c,d},q,z,x});
 }
 std::cerr<<"raw endpoint pairs "<<P.size()<<'\n';
 std::ifstream O(argv[2]);
 std::array<unsigned,7> foot;unsigned orbit,id,aug;
 Lin H;while(O>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>orbit>>id>>aug){
  H=Lin{};
  auto embed=[&](unsigned e,unsigned v){unsigned z=0;for(unsigned j=0;j<4;j++)if(C[e]>>j&1)z|=v<<(4*j);return z;};
  for(unsigned e=0;e<7;e++)for(unsigned u=foot[e];u;u&=u-1)H.add(embed(e,__builtin_ctz(u)),1<<H.r);
  assert(H.r==6);
  std::array<unsigned,7> off{};
  std::vector<unsigned> positions;
  for(unsigned e=0;e<7;e++){
   off[e]=positions.size();
   for(unsigned u=foot[e];u;u&=u-1)positions.push_back(H.encode(embed(e,__builtin_ctz(u))));
  }
  assert(positions.size()==12);
  Lin Eval;for(unsigned j=0;j<6;j++){
   unsigned x=0;for(unsigned i=0;i<positions.size();i++)x|=(positions[i]>>j&1)<<i;
   assert(Eval.add(x,1<<j));
  }
  assert(Eval.add(aug,1<<6));
  auto resid=[&](unsigned x){for(int j=11;j>=0;j--)if(x>>j&1)x^=Eval.P[j];return x;};
  std::array<unsigned,4096> residue;
  std::array<bool,4096> forbid{};
  for(unsigned x=0;x<4096;x++)residue[x]=resid(x);
  for(unsigned x=0;x<12;x++)forbid[residue[1<<x]]=true;
  if(forbid[0])continue;
  std::array<std::vector<std::vector<std::pair<unsigned,W>>>,7> raw;
  for(unsigned e=0;e<7;e++){
   const auto &L=Local(foot[e]);raw[e].resize(M);
   for(unsigned x=0;x<M;x++){
    std::array<W,128>Q{};for(unsigned g=0;g<36;g++){unsigned p=L[x][g];if(p!=255)Q[p]|=W(1)<<g;}
    for(unsigned p=0;p<128;p++)if(Q[p])raw[e][x].emplace_back(p<<off[e],Q[p]);
   }
  }
  struct Row{unsigned p,r;MM G;std::array<unsigned,4>f;};
  std::vector<Row> R;
  uint64_t in=0,out=0;
  for(const auto &[f,q,B,X]:P){
   unsigned e0=7;W alive=~W(0);
   if(q==Label{}){
    for(unsigned e=0;e<7;e++)if(X[e]){assert(e0==7);e0=e;}
    assert(e0!=7);alive=~members[X[e0]];
   }
   MM Gm;
   auto f0=[&](auto &self,unsigned e,unsigned p)->void{
    if(e==7){
     if(p&&!residue[p]){R.push_back({p,residue[p],Gm,f});in+=!residue[p];out+=!!residue[p];}
     return;
    }
    for(auto [r,m]:raw[e][B[e]]){
     if(e==e0)m&=alive;
     if(!m)continue;
     Gm[e]=m;self(self,e+1,p|r);
    }
   };f0(f0,0,0);
  }
  std::cout<<"profile";for(auto x:foot)std::cout<<' '<<x;std::cout<<' '<<orbit<<' '<<id<<' '<<aug<<' '<<R.size()<<'\n';
  for(const auto& [p,r,g,f]:R){
   std::cout<<"pair";for(auto x:f)std::cout<<' '<<x;std::cout<<' '<<p<<' '<<r;for(auto u:g)std::cout<<' '<<u;std::cout<<'\n';
  }
  std::cerr<<"foot";for(auto x:foot)std::cerr<<' '<<x;std::cerr<<" in "<<in<<" out "<<out<<'\n';
 }
}
