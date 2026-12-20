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
 unsigned orbit;W total=0;std::array<W,3> hist{};
 std::ifstream R(argv[4]);unsigned span,pairs,lines,two_lines;uint32_t cov;W admitted;
 while(O>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>orbit){
  for(unsigned x:foot){unsigned v;if(!(R>>v)||v!=x)return 9;}
  unsigned row;R>>row>>span>>pairs>>lines>>two_lines>>cov>>admitted;if(row!=orbit)return 10;
  if(!lines)continue;
  Lin H;
  auto embed=[&](unsigned e,unsigned v){unsigned z=0;for(unsigned j=0;j<4;j++)if(C[e]>>j&1)z|=v<<(4*j);return z;};
  for(unsigned e=0;e<7;e++)for(unsigned u=foot[e];u;u&=u-1)H.add(embed(e,__builtin_ctz(u)),1<<H.r);
  if(H.r!=5)return 5;
  std::array<std::vector<uint32_t>,7> cache;
  std::array<std::array<unsigned,32>,7> req{};
  for(unsigned e=0;e<7;e++){
   std::vector<unsigned> pos;
   for(unsigned u=foot[e];u;u&=u-1)pos.push_back(H.encode(embed(e,__builtin_ctz(u))));
   std::array<uint32_t,128>B{};
   for(unsigned l=1;l<32;l++){unsigned p=0;for(unsigned j=0;j<pos.size();j++)p|=(__builtin_popcount(pos[j]&l)&1)<<j;req[e][l]=p;B[p]|=1u<<l;}
   const auto& R=Local(foot[e]);
   cache[e].resize(M);
   for(unsigned j=0;j<M;j++)for(unsigned g=0;g<36;g++)if(R[j][g]!=255)cache[e][j]|=B[R[j][g]];
  }
  std::array<std::vector<MM>,32> Pair;
  auto gmask=[&](unsigned e,unsigned x,unsigned l){
   const auto &k=Local(foot[e])[x];W a=0;
   for(unsigned j=0;j<36;j++)if(k[j]==req[e][l])a|=W(1)<<j;
   return a;
  };
  if(span>=3)for(const auto&A:atlas){
   uint32_t y=cache[0][A[0]];
   for(unsigned e=1;e<7&&y;e++)y&=cache[e][A[e]];
   for(;y;y&=y-1){
    unsigned v=__builtin_ctz(y);MM ok;
    for(unsigned e=0;e<7;e++)ok[e]=gmask(e,A[e],v);
    Pair[v].push_back(ok);
   }
  }
  for(auto &X:Pair){std::sort(X.begin(),X.end());X.erase(std::unique(X.begin(),X.end()),X.end());}
  std::vector<Row> Lns;std::set<std::pair<std::array<unsigned,3>,MM>> dedup;
  for(const auto &[z,Mask]:triples){
   auto [A,B]=z;uint32_t a=cache[0][A[0]],b=cache[0][B[0]];
   for(unsigned e=1;e<7&&(a&&b);e++){a&=cache[e][A[e]];b&=cache[e][B[e]];}
   for(unsigned ta=a;ta;ta&=ta-1)for(unsigned tb=b;tb;tb&=tb-1){
    unsigned v=__builtin_ctz(ta),w=__builtin_ctz(tb);
    if(v==w||!(cov>>(v^w)&1))continue;
    std::array<unsigned,3>X{v,w,v^w};std::sort(X.begin(),X.end());MM ok;bool yes=true;
    for(unsigned e=0;e<7;e++){
     ok[e]=Mask[e]&gmask(e,A[e],v)&gmask(e,B[e],w);
     if(!ok[e]){yes=false;break;}
    }
    if(yes&&dedup.insert({X,ok}).second)Lns.push_back({X,ok});
   }
  }

  W n2=0,n3=0;unsigned depth=Lns.empty()?0:2;
  for(unsigned i=0;i<Lns.size()&&depth<4;i++){
   const auto &[U,A]=Lns[i];
   Lin S;S.add(U[0]);S.add(U[1]);
   for(unsigned v=1;v<32&&depth<4;v++){
    Lin T=S;if(!T.add(v))continue;
    for(const auto &B:Pair[v]){
     MM AB;bool ok=true;
     for(unsigned e=0;e<7;e++){AB[e]=A[e]&B[e];if(!AB[e]){ok=false;break;}}
     ++n2;if(!ok)continue;
     depth=3;
     if(span==3)break;
     for(unsigned w=v+1;w<32&&depth<4;w++){
      Lin C=T;if(!C.add(w))continue;
      for(const auto &E:Pair[w]){
       bool ok=true;for(unsigned e=0;e<7;e++)if(!(AB[e]&E[e])){ok=false;break;}
       ++n3;if(ok){depth=4;break;}
      }
     }
     if(depth==4)break;
    }
   }
  }
  std::cout.flush();
  if(depth>=2)hist[depth-2]+=orbit;
  total+=orbit;
  for(unsigned u:foot)std::cout<<u<<' ';
  std::cout<<orbit<<' '<<span<<' '<<Lns.size()<<' '<<n2<<' '<<n3<<' '<<depth<<'\n'<<std::flush;
 }
 std::cerr<<"footprints targeted "<<total<<" joint triple "<<hist[0]<<" triple+pair "<<hist[1]<<" triple+two pairs "<<hist[2]<<'\n';
}
