// Exact relaxed-gauge rank-two correction incidence atlas for dimension-six ten-slot footprints.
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
 std::ifstream R(argv[4]);unsigned span,pairs,lines,two_lines;uint64_t cov;W admitted;
 while(O>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>orbit){
  for(unsigned x:foot){unsigned v;if(!(R>>v)||v!=x)return 9;}
  unsigned row;R>>row>>span>>pairs>>lines>>two_lines>>cov>>admitted;if(row!=orbit)return 10;
  if(!lines)continue;
  Lin H;
  auto embed=[&](unsigned e,unsigned v){unsigned z=0;for(unsigned j=0;j<4;j++)if(C[e]>>j&1)z|=v<<(4*j);return z;};
  for(unsigned e=0;e<7;e++)for(unsigned u=foot[e];u;u&=u-1)H.add(embed(e,__builtin_ctz(u)),1<<H.r);
  if(H.r!=6)return 5;
  std::array<std::vector<uint64_t>,7> cache;
  std::array<std::array<unsigned,64>,7> req{};
  for(unsigned e=0;e<7;e++){
   std::vector<unsigned> pos;
   for(unsigned u=foot[e];u;u&=u-1)pos.push_back(H.encode(embed(e,__builtin_ctz(u))));
   std::array<uint64_t,128>B{};
   for(unsigned l=1;l<64;l++){unsigned p=0;for(unsigned j=0;j<pos.size();j++)p|=(__builtin_popcount(pos[j]&l)&1)<<j;req[e][l]=p;B[p]|=W(1)<<l;}
   const auto& R=Local(foot[e]);
   cache[e].resize(M);
   for(unsigned j=0;j<M;j++)for(unsigned g=0;g<36;g++)if(R[j][g]!=255)cache[e][j]|=B[R[j][g]];
  }
  std::array<std::vector<MM>,64> Pair;
  auto gmask=[&](unsigned e,unsigned x,unsigned l){
   const auto &k=Local(foot[e])[x];W a=0;
   for(unsigned j=0;j<36;j++)if(k[j]==req[e][l])a|=W(1)<<j;
   return a;
  };
  if(span>=3)for(const auto&A:atlas){
   uint64_t y=cache[0][A[0]];
   for(unsigned e=1;e<7&&y;e++)y&=cache[e][A[e]];
   for(;y;y&=y-1){
    unsigned v=__builtin_ctzll(y);MM ok;
    for(unsigned e=0;e<7;e++)ok[e]=gmask(e,A[e],v);
    Pair[v].push_back(ok);
   }
  }
  for(auto &X:Pair){std::sort(X.begin(),X.end());X.erase(std::unique(X.begin(),X.end()),X.end());}
  std::vector<Row> Lns;std::set<std::pair<std::array<unsigned,3>,MM>> dedup;
  for(const auto &[z,Mask]:triples){
   auto [A,B]=z;uint64_t a=cache[0][A[0]],b=cache[0][B[0]];
   for(unsigned e=1;e<7&&(a&&b);e++){a&=cache[e][A[e]];b&=cache[e][B[e]];}
   for(unsigned ta=a;ta;ta&=ta-1)for(unsigned tb=b;tb;tb&=tb-1){
    unsigned v=__builtin_ctzll(ta),w=__builtin_ctzll(tb);
    if(v==w||!(cov>>(v^w)&1))continue;
    std::array<unsigned,3>X{v,w,v^w};std::sort(X.begin(),X.end());MM ok;bool yes=true;
    for(unsigned e=0;e<7;e++){
     ok[e]=Mask[e]&gmask(e,A[e],v)&gmask(e,B[e],w);
     if(!ok[e]){yes=false;break;}
    }
    if(yes&&dedup.insert({X,ok}).second)Lns.push_back({X,ok});
   }
  }


  auto same=[](MM A,const MM& B){for(unsigned e=0;e<7;e++)A[e]&=B[e];return A;};
  auto good=[](const MM&A){return std::all_of(A.begin(),A.end(),[](auto u){return u!=0;});};
  auto addmask=[](MM &A,const MM&B){for(unsigned e=0;e<7;e++)A[e]|=B[e];};
  MM full;full.fill((W(1)<<36)-1);
  std::map<std::array<unsigned,3>,MM> LM;
  for(const auto &[u,a]:Lns)addmask(LM[u],a);
  std::array<MM,64> PM{};
  for(unsigned j=1;j<64;j++)for(const auto&a:Pair[j])addmask(PM[j],a);
  struct P {W span;MM gauge;};
  std::array<std::vector<P>,10> sets;
  auto rec=[&](auto &self,std::vector<unsigned>&q,W H,MM g)->void{
   sets[q.size()].push_back({H,g});
   if(q.size()>=7)return;
   for(unsigned v=q.back()+1;v<64;v++)if(!(H>>v&1)){
    auto a=g;bool ok=true;
    for(unsigned u:q){
     a=same(a,PM[u^v]);
     if(!good(a)){ok=false;break;}
    }
    if(!ok)continue;
    for(unsigned j=0;j<q.size()&&ok;j++)for(unsigned k=0;k<j;k++){
      auto u=q[j],w=q[k];std::array<unsigned,3> key{u^w,u^v,w^v};std::sort(key.begin(),key.end());
      auto hit=LM.find(key);if(hit==LM.end()){ok=false;break;}
      a=same(a,hit->second);if(!good(a)){ok=false;break;}
    }
    if(!ok)continue;
    W h=H;for(W p=H;p;p&=p-1)h|=W(1)<<(v^__builtin_ctzll(p));
    q.push_back(v);self(self,q,h,a);q.pop_back();
   }
  };
  std::vector<unsigned> root{0};rec(rec,root,1,full);
  for(unsigned n=1;n<10;n++){
   std::map<W,MM> rem;
   for(const auto& [v,g]:sets[n])addmask(rem[v],g);
   sets[n].clear();
   for(const auto& [v,g]:rem)sets[n].push_back({v,g});
  }
  std::cout<<"geometry";for(unsigned u:foot)std::cout<<' '<<u;
  std::cout<<" weight "<<orbit<<" class-span counts";
  for(unsigned n=1;n<8;n++)std::cout<<' '<<sets[n].size();
  std::cout<<'\n';
  std::vector<unsigned> shape;
  auto shapes=[&](auto &self,unsigned n,unsigned cap)->void{
   if(!n){
    if(shape.size()<3||shape.size()>7||shape[0]<3)return;
    auto join=[&](auto &walk,unsigned p,W h,MM g)->bool{
     if(p==shape.size())return true;
     if(shape[p]==1)return true; // remaining classes are all singletons
     for(const auto &[v,a]:sets[shape[p]]){
      if((v&h)!=1)continue;
      auto r=same(g,a);if(!good(r))continue;
      W h2=0;
      for(W S=v;S;S&=S-1)for(W T=h;T;T&=T-1)h2|=W(1)<<(__builtin_ctzll(S)^__builtin_ctzll(T));
      if(walk(walk,p+1,h2,r))return true;
     }
     return false;
    };
    bool hit=join(join,0,1,full);
    std::cout<<"shape "<<hit;for(unsigned x:shape)std::cout<<' '<<x;std::cout<<'\n';
   }else for(unsigned x=std::min(n,cap);x>=1;x--){shape.push_back(x);self(self,n-x,x);shape.pop_back();}
  };
  shapes(shapes,9,7);
 }

 std::cerr<<"footprints targeted "<<total<<" joint triple "<<hist[0]<<" triple+pair "<<hist[1]<<" triple+two pairs "<<hist[2]<<'\n';
}
