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
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=6)return 1;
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
 std::ifstream R(argv[4]), U0(argv[5]);unsigned span,pairs,lines,two_lines;uint32_t cov;W admitted;
 while(O>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>orbit){
  for(unsigned x:foot){unsigned v;if(!(R>>v)||v!=x)return 9;}
  unsigned row;R>>row>>span>>pairs>>lines>>two_lines>>cov>>admitted;if(row!=orbit)return 10;
  for(unsigned x:foot){unsigned v;if(!(U0>>v)||v!=x)return 18;}
  unsigned uorb,aff,large,n,valid,cl;U0>>uorb>>aff>>large>>n>>valid>>cl;if(uorb!=orbit)return 19;
  if(cl||aff<4)continue;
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

  std::array<unsigned,1024> residue;
  std::array<bool,1024> forbid{};
  for(unsigned x=0;x<1024;x++)residue[x]=resid(x);
  for(unsigned x=0;x<10;x++)forbid[residue[1<<x]]=true;
  if(forbid[0])return 20;
  std::array<std::array<std::vector<std::pair<unsigned,W>>,856>,7> raw;
  if(M!=856)return 21;
  for(unsigned e=0;e<7;e++)for(unsigned x=0;x<M;x++){
   std::array<W,128>Q{};for(unsigned g=0;g<36;g++){unsigned p=(*local[e])[x][g];if(p!=255)Q[p]|=W(1)<<g;}
   for(unsigned p=0;p<128;p++)if(Q[p])raw[e][x].emplace_back(p<<off[e],Q[p]);
  }
  std::array<bool,1024> usecoset{};
  auto rec=[&](const std::array<std::vector<std::pair<unsigned,W>>,7>& D, auto &&final){
   MM Y;
   auto f=[&](auto &self,unsigned e,unsigned p)->void{
    if(e==7){final(p,Y);return;}
    for(auto [q,h]:D[e]){Y[e]=h;self(self,e+1,p|q);}
   };f(f,0,0);
  };
  std::set<std::pair<unsigned,MM>> templates;
  for(const auto &[z,Mask]:triples){
   auto [A,B]=z;Leaf C;
   for(unsigned e=0;e<7;e++){U u=Blocks[A[e]]^Blocks[B[e]];if(!Xs.count(u))return 15;C[e]=Id[u];}
   std::array<Leaf,3>D{A,B,C};
   for(unsigned i=0;i<3;i++){
    const auto &U=D[i],&V=D[(i+1)%3];std::array<W,7>L;
    bool ok=true;for(unsigned e=0;e<7;e++){L[e]=Mask[e]&ins[e][U[e]];if(!L[e]){ok=false;break;}}
    if(!ok)continue;
    std::array<std::vector<std::pair<unsigned,W>>,7> P;
    for(unsigned e=0;e<7;e++)for(auto [q,h]:raw[e][V[e]])if(L[e]&h)P[e].emplace_back(q,L[e]&h);
    rec(P,[&](unsigned p,const MM&Q){unsigned z=residue[p];if(z&&!forbid[z]){templates.emplace(p,Q);usecoset[z]=true;}});
   }
  }
  std::array<std::set<MM>,1024> pairs;
  if(!templates.empty())for(auto A:atlas){
   std::array<std::vector<std::pair<unsigned,W>>,7>D;
   for(unsigned e=0;e<7;e++){D[e]=raw[e][A[e]];if(D[e].empty())break;}
   rec(D,[&](unsigned p,const MM&Q){if(usecoset[residue[p]])pairs[p].insert(Q);});
  }
  unsigned ell=0;
  for(unsigned j=0;j<positions.size();j++)ell|=(__builtin_popcount(positions[j]&v)&1)<<j;
  W opts=0;for(auto &u:pairs)opts+=u.size();
  W probes=0,templatepass=0,node=0;bool hit=false;
  for(auto &[p,A]:templates){
   Lin S;S.add(ell);
   std::vector<std::pair<unsigned,std::vector<MM>>> P;
   for(unsigned q=0;q<1024;q++)if(q!=p&&q!=(p^ell)&&residue[q]==residue[p]){
    std::vector<MM> G;
    for(const auto &M:pairs[q]){
     MM Y;bool ok=true;for(unsigned e=0;e<7;e++){Y[e]=A[e]&M[e];if(!Y[e]){ok=false;break;}}
     if(ok)G.push_back(Y);
    }
    if(!G.empty())P.emplace_back(p^q,std::move(G));
   }
   for(auto &[q,X]:P)S.add(q);
   if(S.r<4)continue;
   ++templatepass;
   Lin H;H.add(ell);
   auto search=[&](auto &self,unsigned i,const Lin &S,const MM&X)->bool{
    ++node;
    if(S.r>=4)return true;
    Lin Z=S;
    for(unsigned j=i;j<P.size();j++)Z.add(P[j].first);
    if(Z.r<4)return false;
    for(unsigned j=i;j<P.size();j++){
     const auto &[q,C]=P[j];Lin H=S;if(!H.add(q))continue;
     for(const auto&M:C){
      MM Y;bool ok=true;
      for(unsigned e=0;e<7;e++){Y[e]=X[e]&M[e];if(!Y[e]){ok=false;break;}}
      ++probes;
      if(ok&&self(self,j+1,H,Y))return true;
     }
    }
    return false;
   };
   if(search(search,0,H,A)){hit=true;break;}
  }
  total+=orbit;if(hit)yes+=orbit;else no+=orbit;
  for(unsigned e:foot)std::cout<<e<<' ';
  std::cout<<orbit<<' '<<templates.size()<<' '<<opts<<' '<<templatepass<<' '<<node<<' '<<probes<<' '<<hit<<'\n'<<std::flush;
 }
 std::cerr<<"footprints "<<total<<" no triple plus three pairs "<<no<<" allowed "<<yes<<'\n';
}
