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
std::array<std::array<U,65536>,36> Resid{};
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
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc<4||argc>5)return 1;
 Lin Out;
 for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;C[i]=c;if(!Out.add(mat(a,b),1<<i))return 2;}
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  unsigned y=0,x=mat(a,b);for(int j=15;j>=0;j--)if((x>>j&1)&&Out.P[j]){x^=Out.P[j];y^=Out.coord[j];}D[a][b]=y;
 }
 unsigned n;std::cin>>n;if(n!=36)return 3;
 for(unsigned i=0;i<n;i++){
  std::array<U,7>B;for(unsigned j=0;j<7;j++){auto&t=G[i][j];std::cin>>t.a>>t.b>>t.c;B[j]=mat(t.a,t.b);}
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=B[j];if(members[x]>>i&1)return 4;members[x]|=W(1)<<i;coords[i][x]=q;}
  Lin X;for(U y:B)X.add(y);for(unsigned q=0;q<65536;q++){unsigned x=q;for(int z=15;z>=0;z--)if(x>>z&1)x^=X.P[z];Resid[i][q]=x;}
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
 const unsigned count_limit=argc>4?std::stoi(argv[4]):700;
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
  using Label=std::array<W,3>;
  struct Option{const Pair*A;unsigned v;MM g;};
  std::vector<Option> options;
  std::array<std::array<unsigned,32>,7> req{};
  for(unsigned e=0;e<7;e++)for(unsigned v=1;v<32;v++){
   unsigned p=0,j=0;for(unsigned r=foot[e];r;r&=r-1){
    const unsigned q=H.encode(embed(e,__builtin_ctz(r)));p|=(__builtin_popcount(q&v)&1)<<j++;
   }req[e][v]=p;
  }
  std::map<Label,std::vector<unsigned>> index;
  for(const auto&A:Pairs){
   uint32_t y=cache[0][A.Y[0]];
   for(unsigned i=1;i<7&&y;i++)y&=cache[i][A.Y[i]];
   for(;y;y&=y-1){
    const unsigned v=__builtin_ctz(y);MM ok;
    for(unsigned e=0;e<7;e++){
     ok[e]=0;const auto& K=Local(foot[e])[A.Y[e]];
     for(unsigned j=0;j<36;j++)if(K[j]==req[e][v])ok[e]|=W(1)<<j;
    }
    if(A.q==Label{}){
     unsigned e=0;while(e<7&&!A.X[e])++e;
     if(e==7)std::abort();
     for(unsigned k=e+1;k<7;k++)if(A.X[k])std::abort();
     ok[e]&=~members[A.X[e]];if(!ok[e])continue;
    }
    index[A.q].push_back(options.size());options.push_back({&A,v,ok});
   }
   if(options.size()>count_limit)break;
  }
  unsigned on=options.size();if(on>count_limit)continue;
  const auto merge=[](const MM&A,const MM&B,MM&C){
   for(unsigned e=0;e<7;e++){C[e]=A[e]&B[e];if(!C[e])return false;}return true;
  };
  const auto sum=[](const Label&p,const Label&q){return Label{p[0]^q[0],p[1]^q[1],p[2]^q[2]};};
  const auto incs=[&](const Leaf&X,const MM&A){
   uint32_t keep=cv; // replaced below with all potential covectors; extra relation need not be rank two
   keep=0xfffffffeu;
   for(unsigned e=0;e<7&&keep;e++){
    W K=A[e]&members[X[e]];unsigned allowed=0;
    for(;K;K&=K-1){
     unsigned t=__builtin_ctzll(K),z=coords[t][X[e]],p=0,j=0;
     for(unsigned r=foot[e];r;r&=r-1){
      unsigned q=__builtin_ctz(r),id=0;while(id<7&&G[t][id].c!=q)++id;if(id==7)std::abort();
      p|=(z>>id&1)<<j++;
     }
     for(unsigned v=1;v<32;v++)if(req[e][v]==p)allowed|=1u<<v;
    }
    keep&=allowed;
   }
   return keep;
  };
  auto available=[&](const Leaf&X,const MM&A,const Lin& S){
   for(uint32_t q=incs(X,A);q;q&=q-1){Lin Y=S;if(Y.add(__builtin_ctz(q)))return true;}
   return false;
  };

  bool cap=false,tri=false;W cap_joint=0,tri_joint=0,ncap=0,ntri=0,nedges=0;
  struct Hash{size_t operator()(const Label&x)const{auto q=x[0]^(x[1]*0xa0761d6478bd642fULL)^(x[2]*0xe7037ed1a0b428dbULL);q^=q>>29;return (q*0x2127599bf4325c37ULL)^(q>>47);}};
  using Edge=std::pair<uint16_t,uint16_t>;
  std::unordered_map<Label,std::vector<Edge>,Hash> graph;
  graph.reserve(400000);
  for(unsigned i=0;i<on;i++)for(unsigned j=i+1;j<on;j++){
   const auto&A=options[i],&B=options[j];if(A.v==B.v)continue;
   MM AB;if(!merge(A.g,B.g,AB))continue;
   const auto r=sum(A.A->q,B.A->q);
   graph[r].emplace_back(i,j);++nedges;
   if(!tri){
    auto f=index.find(r);if(f==index.end())continue;
    Leaf X;for(unsigned e=0;e<7;e++)X[e]=A.A->X[e]^B.A->X[e];
    Lin S;S.add(A.v);S.add(B.v);
    for(unsigned k:f->second)if(k>j&&!tri){
     const auto&C=options[k];Lin T=S;if(!T.add(C.v))continue;
     MM ABC;if(!merge(AB,C.g,ABC))continue;
     Leaf Y;for(unsigned e=0;e<7;e++)Y[e]=X[e]^C.A->X[e];++ntri;
     uint32_t possible=incs(Y,ABC);if(!possible)continue;
     for(unsigned l=0;l<on&&!tri;l++)if(l!=i&&l!=j&&l!=k){
      const auto&D=options[l];Lin F=T;if(!F.add(D.v))continue;
      MM ABCD;if(!merge(ABC,D.g,ABCD))continue;
      ++tri_joint;if(available(Y,ABCD,F))tri=true;
     }
    }
   }
  }

  auto join=[&](const std::vector<Edge>&L,unsigned pivot=7,unsigned force=36){
   for(auto [i,j]:L){
    if(cap)break;
    const auto&A=options[i],&B=options[j];MM AB;merge(A.g,B.g,AB);
    if(pivot<7)AB[pivot]&=W(1)<<force;
    Lin S;S.add(A.v);S.add(B.v);
    const auto first=std::lower_bound(L.begin(),L.end(),Edge{uint16_t(j+1),0});
    for(auto itr=first;itr!=L.end()&&!cap;++itr){
     const auto [k,l]=*itr;const auto&C=options[k],&D=options[l];
     if(A.A->q==Label{}&&B.A->q==Label{}&&C.A->q==Label{}&&D.A->q==Label{})continue;
     Lin F=S;if(!F.add(C.v)||!F.add(D.v))continue;
     ++ncap;
     MM ABC,ABCD;if(!merge(AB,C.g,ABC)||!merge(ABC,D.g,ABCD))continue;
     ++cap_joint;
     Leaf Z;for(unsigned e=0;e<7;e++)Z[e]=A.A->X[e]^B.A->X[e]^C.A->X[e]^D.A->X[e];
     if(available(Z,ABCD,F))cap=true;
    }
   }
  };
  auto keys=[&](Edge E,unsigned p,auto&& func){
   const auto&A=options[E.first],&B=options[E.second];
   unsigned x=A.A->X[p]^B.A->X[p];
   for(W w=A.g[p]&B.g[p];w;w&=w-1){
    const unsigned g=__builtin_ctzll(w);func((g<<16)|Resid[g][x]);
   }
  };
  for(const auto &[r,L]:graph){
   if(cap)break;
   if(L.size()<2048){join(L);continue;}
   unsigned pivot=7;W best=~W(0);
   for(unsigned p=0;p<7;p++){
    std::unordered_map<unsigned,unsigned> Q;
    for(unsigned j=0;j<L.size();j+=L.size()/384)keys(L[j],p,[&](unsigned x){++Q[x];});
    W total=0;for(auto [k,v]:Q)total+=W(v)*v;
    if(total<best){best=total;pivot=p;}
   }
   std::unordered_map<unsigned,std::vector<Edge>> Q;
   for(const auto& E:L)keys(E,pivot,[&](unsigned x){Q[x].push_back(E);});
   for(auto &[key,R]:Q){join(R,pivot,key>>16);if(cap)break;}
  }
  for(unsigned u:foot)std::cout<<u<<' ';
  std::cout<<orbit<<' '<<span<<' '<<on<<' '<<ntri<<' '<<tri_joint<<' '<<tri<<' '<<ncap<<' '<<cap_joint<<' '<<cap<<' '<<nedges<<'\n'<<std::flush;
 }
}
