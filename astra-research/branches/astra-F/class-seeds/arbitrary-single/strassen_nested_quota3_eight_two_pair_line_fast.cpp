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
#include <unordered_map>
#include <vector>
using U=uint16_t;using W=uint64_t;
using Leaf=std::array<U,7>;
struct Pt{unsigned a,b,c;};
std::array<std::array<unsigned,16>,16>D;
std::array<std::array<U,16>,16>Miss;
using Label=std::array<W,3>;
struct Hash {size_t operator()(Label x)const{W a=x[0]^(x[1]*0xa0761d6478bd642fULL)^(x[2]*0xe7037ed1a0b428dbULL);a^=a>>29;return (a*0x2127599bf4325c37ULL)^(a>>47);}};
std::array<unsigned,7> BA,BB;
std::array<std::array<Pt,7>,36> G;
std::array<unsigned,7>C;
std::array<W,65536>members{};
std::array<std::array<unsigned char,65536>,36> coords{};
std::array<std::array<U,128>,36> gaugeMats{};
bool rankOne(U x){if(!x)return false;unsigned q=(x>>(4*(__builtin_ctz(x)/4)))&15;for(unsigned r=0;r<4;r++){unsigned w=(x>>(4*r))&15;if(w&&w!=q)return false;}return true;}
U mat(unsigned a,unsigned b){U X=0;for(int j=0;j<4;j++)if(a>>j&1)X|=b<<(4*j);return X;}
Leaf block(unsigned a,unsigned b){
 Leaf S{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned w=D[(a>>(4*i))&15][(b>>(4*j))&15];while(w){unsigned k=__builtin_ctz(w);w&=w-1;S[k]|=1<<(4*i+j);}
 }return S;
}
std::vector<Leaf> singleton(Label q){
 std::array<std::array<U,4>,4>R{};unsigned u=4;
 for(unsigned i=0;i<16;i++){
   const unsigned p=9*i,a=p>>6,b=p&63;
   W x=q[a]>>b;if(b>55)x|=q[a+1]<<(64-b);x&=511;
   R[i/4][i%4]=x;if(x&&u==4)u=i/4;
 }
 if(u==4){
  std::vector<Leaf>L;
  for(unsigned e=0;e<7;e++)for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++){Leaf U{};U[e]=mat(a,b);L.push_back(U);}
  return L;
 }
 std::set<std::pair<unsigned,unsigned>>S;
 for(unsigned a=1;a<16;a++){
  std::array<std::vector<unsigned>,4>B;
  for(unsigned j=0;j<4;j++)for(unsigned b=0;b<16;b++)if(Miss[a][b]==R[u][j])B[j].push_back(b);
  for(unsigned b:B[0])for(unsigned c:B[1])for(unsigned d:B[2])for(unsigned e:B[3]){
   const std::array<unsigned,4> T{b,c,d,e};std::array<std::vector<unsigned>,4>A;
   A[u].push_back(a);
   for(unsigned i=0;i<4;i++)if(i!=u)for(unsigned x=0;x<16;x++){
    bool ok=true;for(unsigned j=0;j<4;j++)if(Miss[x][T[j]]!=R[i][j]){ok=false;break;}
    if(ok)A[i].push_back(x);
   }
   for(unsigned f:A[0])for(unsigned g:A[1])for(unsigned h:A[2])for(unsigned k:A[3])S.emplace(f+(g<<4)+(h<<8)+(k<<12),b+(c<<4)+(d<<8)+(e<<12));
  }
 }
 std::vector<Leaf>L;for(auto [a,b]:S)L.push_back(block(a,b));return L;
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
 for(unsigned i=0;i<7;i++){unsigned a,b,c;std::cin>>a>>b>>c;C[i]=c;BA[i]=a;BB[i]=b;if(!Out.add(mat(a,b),1<<i))return 2;}
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  unsigned y=0,x=mat(a,b);for(int j=15;j>=0;j--)if((x>>j&1)&&Out.P[j]){x^=Out.P[j];y^=Out.coord[j];}D[a][b]=y;unsigned z=0,k=0;for(unsigned i=0;i<16;i++)if(!Out.P[i])z|=((x>>i&1)<<k++);if(k!=9)return 8;Miss[a][b]=z;
 }
 unsigned n;std::cin>>n;if(n!=36)return 3;
 for(unsigned i=0;i<n;i++){
  std::array<U,7>B;for(unsigned j=0;j<7;j++){auto&t=G[i][j];std::cin>>t.a>>t.b>>t.c;B[j]=mat(t.a,t.b);}
  for(unsigned q=0;q<128;q++){U x=0;for(unsigned j=0;j<7;j++)if(q>>j&1)x^=B[j];if(members[x]>>i&1)return 4;members[x]|=W(1)<<i;coords[i][x]=q;gaugeMats[i][q]=x;}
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
  if(span<2)continue;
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


  bool line=false;W nprec=0,npoint=0,nfit=0,zero_cases=0;
  std::unordered_map<Label,std::vector<Leaf>,Hash> points;
  std::array<unsigned,7> order;for(unsigned i=0;i<7;i++)order[i]=i;
  std::sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return __builtin_popcount(foot[a])>__builtin_popcount(foot[b]);});
  std::array<std::array<std::array<std::vector<U>,128>,36>,7> vals;
  for(unsigned e=0;e<7;e++)for(unsigned g=0;g<36;g++){
   std::vector<unsigned> selected;bool yes=true;
   for(unsigned u=foot[e];u;u&=u-1){const unsigned t=__builtin_ctz(u);unsigned j=0;while(j<7&&G[g][j].c!=t)++j;if(j==7){yes=false;break;}selected.push_back(j);}
   if(!yes)continue;
   for(unsigned i=0;i<128;i++){unsigned p=0;for(unsigned j=0;j<selected.size();j++)p|=(i>>selected[j]&1)<<j;vals[e][g][p].push_back(gaugeMats[g][i]);}
  }
  std::array<std::unordered_map<U,std::array<uint32_t,36>>,7> mask;
  auto local=[&](unsigned e,U x,W g){
   auto p=mask[e].find(x);
   if(p==mask[e].end()){
    std::array<uint32_t,36> H{};
    for(W u=members[x];u;u&=u-1){unsigned t=__builtin_ctzll(u),q=coords[t][x],pat=0,j=0;bool yes=true;
     for(unsigned l=foot[e];l;l&=l-1){const unsigned k=__builtin_ctz(l);unsigned i=0;while(i<7&&G[t][i].c!=k)++i;if(i==7){yes=false;break;}pat|=(q>>i&1)<<j++;}
     if(yes)for(unsigned i=1;i<32;i++)if(req[e][i]==pat)H[t]|=1u<<i;
    }
    p=mask[e].emplace(x,H).first;
   }
   uint32_t z=0;for(;g;g&=g-1)z|=p->second[__builtin_ctzll(g)];
   return z;
  };
  auto ordinary=[&](const Leaf&Z,const MM&AB,uint32_t allow){
   for(unsigned e:order){allow&=local(e,Z[e],AB[e]);if(!allow)return false;}
   return bool(allow);
  };
  auto zero=[&](const Leaf& X,const MM&AB,uint32_t allow){
   std::array<uint32_t,7>K;
   for(unsigned e=0;e<7;e++)K[e]=local(e,X[e],AB[e]);
   for(unsigned e=0;e<7;e++){
    uint32_t keep=allow;for(unsigned i=0;i<7&&keep;i++)if(i!=e)keep&=K[i];
    for(;keep;keep&=keep-1){
     const unsigned v=__builtin_ctz(keep);
     for(W s=AB[e];s;s&=s-1){
      unsigned g=__builtin_ctzll(s);
      for(U y:vals[e][g][req[e][v]]){++npoint;if(rankOne(y^X[e])){++nfit;return true;}}
     }
    }
   }
   return false;
  };
  for(unsigned i=0;i<on&&!line;i++)for(unsigned j=i+1;j<on&&!line;j++){
   const auto&A=options[i],&B=options[j];if(A.v==B.v)continue;
   MM AB;if(!merge(A.g,B.g,AB))continue;
   const auto r=sum(A.A->q,B.A->q);
   Leaf X;for(unsigned e=0;e<7;e++)X[e]=A.A->X[e]^B.A->X[e];
   uint32_t allow=0xfffffffeu&~((1u<<A.v)|(1u<<B.v)|(1u<<(A.v^B.v)));
   ++nprec;
   if(r==Label{}){++zero_cases;if(zero(X,AB,allow)){line=true;break;}continue;}
   auto f=points.find(r);if(f==points.end())f=points.emplace(r,singleton(r)).first;
   for(const auto &P:f->second){
    ++npoint;Leaf Z;bool good=true;
    for(unsigned e:order){Z[e]=X[e]^P[e];if(!(AB[e]&members[Z[e]])){good=false;break;}}
    if(!good)continue;
    ++nfit;
    if(ordinary(Z,AB,allow)){line=true;break;}
   }
  }
  for(unsigned u:foot)std::cout<<u<<' ';
  std::cout<<orbit<<' '<<span<<' '<<on<<' '<<nprec<<' '<<npoint<<' '<<nfit<<' '<<line<<' '<<zero_cases<<'\n'<<std::flush;
 }
}
