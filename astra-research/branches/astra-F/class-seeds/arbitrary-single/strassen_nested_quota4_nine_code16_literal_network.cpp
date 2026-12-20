// Code16 exact network of six full native triangle corrections. Every
// nonzero rectangle covector has an exhaustive physical rank3 atlas.
#include "strassen_nested_rank3_triplet_atlas.hpp"
#include <array>
#include <unordered_map>
#include <functional>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint16_t;using W=uint64_t;using L7=std::array<U,7>;using Four=std::array<W,4>;
struct R{unsigned a,b,c;};
struct Lin{std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 std::pair<unsigned,unsigned> get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if((x>>z&1)&&A[z]){x^=A[z];y^=T[z];}return {x,y};}
};
U mat(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
std::array<R,7>F;std::array<std::array<R,7>,36>G;
std::array<std::array<U,65536>,36>res{};
std::array<std::array<unsigned char,65536>,36>word{};
std::array<std::array<std::vector<U>,65536>,36> fibers;
std::array<W,65536> nat{};
struct Case {
 std::array<std::array<W,65536>,2> N{};W opt=0;int slot=-1;
};
std::map<unsigned,Case> BC;
struct Tile{std::array<unsigned,2>A{},B{};std::array<unsigned,4>C{};};
W atom(unsigned a,unsigned b){W x=0;for(unsigned i=0;i<8;i++)if(a>>i&1)x|=W(b)<<(8*i);return x;}
bool bound(W x,unsigned k){Lin H;for(unsigned i=0;i<8;i++){H.add(x>>(8*i)&255);if(H.r>k)return false;}return true;}
unsigned occ(unsigned a,unsigned b){unsigned n=0;for(unsigned e=0;e<7;e++)if(__builtin_popcount(a&F[e].a)%2 && __builtin_popcount(b&F[e].b)%2)n|=1<<e;return n;}
W tile(const std::array<U,8>&X,const Tile &R){
 W m=0;for(unsigned i=0;i<2;i++)for(unsigned j=0;j<2;j++)for(unsigned k=0;k<4;k++)m|=W((X[R.C[2*i+j]]>>(4*k))&15)<<(8*(4*i+k)+4*j);return m;
}
unsigned project(unsigned u,const std::array<unsigned,2>&V){
 unsigned z=0;for(unsigned i=0;i<2;i++)for(unsigned j=0;j<4;j++)if(V[i]>>j&1)z^=(u>>(4*j)&15)<<(4*i);return z;
}
std::vector<unsigned> allownz(const Lin&R){
 std::vector<unsigned>X{0};for(unsigned b:R.A)if(b){auto U=X;for(unsigned u:U)X.push_back(u^b);}return X;
}
std::array<U,16> fullnative(const L7&Q){
 std::array<U,16> M{};
 for(unsigned e=0;e<7;e++)for(unsigned i=0;i<4;i++)if(F[e].a>>i&1)for(unsigned j=0;j<4;j++)if(F[e].b>>j&1)for(unsigned r=0;r<4;r++)M[4*i+r]^=((Q[e]>>(4*r))&15)<<(4*j);
 return M;
}
std::array<unsigned,65536> rel{};
std::unordered_map<unsigned,bool> outside;
bool exterior(unsigned a,unsigned b){
 const unsigned p=(a<<16)|b;auto t=outside.find(p);if(t!=outside.end())return t->second;
 bool ok=false;for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++){
  unsigned u=0,v=0;for(unsigned k=0;k<4;k++){u|=(a>>(4*k+i)&1)<<k;v|=(b>>(4*k+j)&1)<<k;}
  if(rel[mat(u,v)])ok=true;
 }
 return outside.emplace(p,ok).first->second;
}
std::vector<unsigned> atoms(const L7&Q){
 const auto M=fullnative(Q);Lin A,B;
 for(unsigned i=0;i<16;i++){
  A.add(M[i]);unsigned t=0;for(unsigned j=0;j<16;j++)t|=((M[j]>>i)&1)<<j;B.add(t);
 }
 assert(A.r==B.r&&A.r==3);
 auto L=allownz(B),R=allownz(A);std::vector<unsigned> P;unsigned n=0;
 for(unsigned a:L)if(a)for(unsigned b:R)if(b){
  Lin H;for(unsigned i=0;i<16;i++){H.add(M[i]^((a>>i&1)?b:0));if(H.r>2)break;}
  if(H.r==2){++n;if(exterior(a,b))P.push_back((a<<16)|b);}
 }
 assert(n==28);
 return P;
}
using Label=std::array<W,3>;
struct HashL{std::size_t operator()(const Label&V)const{return (V[0]^0xff51afd7ed558ccdULL)^((V[1]+0xc4ceb9fe1a85ec53ULL)*31)^((V[2]+0x165667919e3779f9ULL)*1021);}};
Lin OW;
std::map<unsigned,std::pair<unsigned,U>> localized;
std::unordered_map<Label,std::vector<unsigned>,HashL> fc;
std::array<std::array<unsigned,16>,16> miss{},raw{};
std::array<std::array<U,512>,16> preL{},preR{};
std::map<unsigned,std::array<U,4>> nib;
const std::array<U,4>& nibble(unsigned a){
 auto q=nib.find(a);if(q!=nib.end())return q->second;
 std::array<U,4> V{};for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)V[i]|=((a>>(4*j+i))&1)<<j;
 return nib.emplace(a,V).first->second;
}
unsigned pack(unsigned a,unsigned b){unsigned p=0;for(unsigned j=0;j<4;j++)if(a>>j&1)p|=b<<(4*j);return p;}
void set9(Label &z,unsigned i,W v){const unsigned a=9*i;z[a>>6]|=v<<(a&63);if((a&63)>55)z[(a>>6)+1]|=v>>(64-(a&63));}
unsigned get9(const Label&z,unsigned i){const unsigned a=9*i;W v=z[a>>6]>>(a&63);if((a&63)>55)v|=z[(a>>6)+1]<<(64-(a&63));return unsigned(v&511);}
using Atom=unsigned;
Label lab(Atom p){Label r{};const auto &A=nibble(p>>16), &B=nibble(p&65535);for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)set9(r,4*i+j,miss[A[i]][B[j]]);return r;}
std::array<U,7> add_raw(const std::array<Atom,3>&V){
 std::array<U,7> Q{};
 for(auto p:V){const auto &A=nibble(p>>16),&B=nibble(p&65535);for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)for(unsigned s=raw[A[i]][B[j]];s;s&=s-1)Q[__builtin_ctz(s)]^=1u<<(4*i+j);}
 return Q;
}
const std::vector<unsigned>& fiber(const Label& q){
 auto f=fc.find(q);if(f!=fc.end())return f->second;
 unsigned m=0;while(!get9(q,m))++m;
 const unsigned a0=m/4,b0=m%4;
 std::vector<unsigned> ans;
 for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++)if(miss[a][b]==get9(q,m)){
  std::array<U,4>L{},R{};
  for(unsigned i=0;i<4;i++)L[i]=i==a0?U(1)<<a:preL[b][get9(q,4*i+b0)];
  for(unsigned j=0;j<4;j++)R[j]=j==b0?U(1)<<b:preR[a][get9(q,4*a0+j)];
  auto go=[&](auto &self,unsigned i,unsigned A,std::array<U,4> R)->void{
   if(i==4){
    auto back=[&](auto &self,unsigned j,unsigned B)->void{
     if(j==4){assert(A&&B);const unsigned p=(A<<16)|B;assert(lab(p)==q);ans.push_back(p);return;}
     for(U w=R[j];w;w&=w-1)self(self,j+1,B|pack(__builtin_ctz(w),1<<j));
    };back(back,0,0);return;
   }
   for(U u=L[i];u;u&=u-1){const auto h=__builtin_ctz(u);auto W=R;
    for(unsigned j=0;j<4;j++)W[j]&=preR[h][get9(q,4*i+j)];
    if(W[0]&&W[1]&&W[2]&&W[3])self(self,i+1,A|pack(h,1<<i),W);
   }
  };go(go,0,0,R);
 }
 std::sort(ans.begin(),ans.end());assert(std::adjacent_find(ans.begin(),ans.end())==ans.end());return fc.emplace(q,std::move(ans)).first->second;
}
struct Tri{std::array<Atom,3>P;Four G;bool operator<(const Tri&q)const{return std::pair{P,G}<std::pair{q.P,q.G};}};
std::vector<std::array<Atom,3>> ordered(const L7&Q){
 const auto M=fullnative(Q);Lin A,B;
 for(unsigned i=0;i<16;i++){
  A.add(M[i]);unsigned t=0;for(unsigned j=0;j<16;j++)t|=((M[j]>>i)&1)<<j;B.add(t);
 }
 assert(A.r==B.r&&A.r==3);
 auto L=allownz(B);std::vector<std::array<Atom,3>> T;
 for(unsigned a:L)if(a)for(unsigned b:L)if(b&&b!=a)for(unsigned c:L)if(c&&c!=a&&c!=b&&c!=(a^b)){
  Lin H;assert(H.add(a,1));assert(H.add(b,2));assert(H.add(c,4));
  unsigned u=0,v=0,w=0;
  for(unsigned i=0;i<16;i++){
   unsigned q=0;for(unsigned j=0;j<16;j++)q|=((M[j]>>i)&1)<<j;
   const auto [res,r]=H.get(q);assert(!res);if(r&1)u|=1u<<i;if(r&2)v|=1u<<i;if(r&4)w|=1u<<i;
  }
  assert(u&&v&&w);T.push_back({(a<<16)|u,(b<<16)|v,(c<<16)|w});
 }
 assert(T.size()==168);return T;
}
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=3)return 1;
 for(auto &t:F){if(!(std::cin>>t.a>>t.b>>t.c)||t.a<1||t.a>15||t.b<1||t.b>15||t.c<1||t.c>15)return 2;}
 for(auto &t:F)if(!OW.add(mat(t.a,t.b),1<<OW.r))return 3;for(unsigned u=0;u<65536;u++)rel[u]=OW.get(u).first;
 unsigned n;if(!(std::cin>>n)||n!=36)return 4;for(auto &g:G)for(auto &t:g){if(!(std::cin>>t.a>>t.b>>t.c)||t.a<1||t.a>15||t.b<1||t.b>15||t.c<1||t.c>15)return 5;}
 for(unsigned g=0;g<36;g++){
  Lin B;for(unsigned j=0;j<7;j++){const auto &t=G[g][j];assert(B.add(mat(t.a,t.b),1<<j));}
  for(unsigned x=0;x<65536;x++){const auto [r,p]=B.get(x);res[g][x]=r;word[g][x]=p;if(!r)nat[x]|=W(1)<<g;}
  for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++){U x=mat(a,b);fibers[g][res[g][x]].push_back(x);}
 }
 auto native_case=[&](unsigned f)->const Case&{
  auto it=BC.find(f);if(it!=BC.end())return it->second;
  assert(__builtin_popcount(f)<=1);const int s=f?__builtin_ctz(f):-1;
  auto &N=BC[f];N.slot=s;
  for(unsigned g=0;g<36;g++){
   unsigned j=0;if(s>=0){while(j<7&&G[g][j].c!=unsigned(s))++j;if(j==7)continue;}
   N.opt|=W(1)<<g;
   for(unsigned q=0;q<128;q++){
    U x=0;for(unsigned k=0;k<7;k++)if(q>>k&1)x^=mat(G[g][k].a,G[g][k].b);
    if(s<0){N.N[0][x]|=W(1)<<g;N.N[1][x]|=W(1)<<g;}
    else N.N[q>>j&1][x]|=W(1)<<g;
   }
  }
  return N;
 };
 std::ifstream Src(argv[1]);std::vector<L7> atlas;L7 X;
 while(Src>>X[0]>>X[1]>>X[2]>>X[3]>>X[4]>>X[5]>>X[6])atlas.push_back(X);
 assert(atlas.size()==323640);

 std::array<unsigned,9> cols{};unsigned nc=0;for(unsigned j=0;j<16;j++)if(!OW.A[j]){if(nc>=9)return 6;cols[nc++]=j;}if(nc!=9)return 7;
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  auto [z,q]=OW.get(mat(a,b));raw[a][b]=q;
  for(unsigned j=0;j<9;j++)miss[a][b]|=(z>>cols[j]&1)<<j;
  preL[b][miss[a][b]]|=1u<<a;preR[a][miss[a][b]]|=1u<<b;
 }
 std::vector<unsigned> zero;
 for(unsigned e=0;e<7;e++)for(unsigned a=1;a<16;a++)for(unsigned b=1;b<16;b++){
  unsigned x=(pack(F[e].a,a)<<16)|pack(F[e].b,b);assert(localized.emplace(x,std::pair{e,mat(a,b)}).second);zero.push_back(x);
 }
 assert(zero.size()==1575);fc.emplace(Label{},std::move(zero));
 std::vector<std::vector<std::array<Atom,3>>> lit(atlas.size());
 std::ifstream I(argv[2]);unsigned id;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,no=0,b0=0,b1=0,b2=0,nchart=0,noch=0,skip=0,ntest=0,nfiber=0;
 const std::array<unsigned,6> triangles{7,25,42,52,193,352};
 while(I>>id>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  unsigned ns;I>>ns;assert(ns);std::vector<W> charts(ns);uint32_t universe=0;
  for(auto &u:charts){I>>u;for(unsigned j=0;j<6;j++)universe|=uint32_t(1)<<(u>>(5*j)&31);}assert(!(universe&1));
  Lin H;std::array<unsigned,4> O;std::array<int,7> oind{},eind{};oind.fill(-1);eind.fill(-1);
  for(unsigned j=0;j<3;j++)eind[E[j]]=j;
  for(unsigned e=0,j=0;e<7;e++)if(std::find(E.begin(),E.end(),e)==E.end()){O[j]=e;oind[e]=j++;}
  for(unsigned e=0;e<7;e++)for(unsigned p=foot[e];p;p&=p-1)H.add(mat(F[e].c,__builtin_ctz(p)),1<<H.r);assert(H.r==5);
  std::array<std::array<U,128>,3> pack{};std::vector<unsigned> coords;
  for(unsigned e=0;e<3;e++){
   unsigned off=coords.size();std::vector<unsigned>P;
   for(unsigned p=foot[E[e]];p;p&=p-1){const auto j=__builtin_ctz(p);auto f=std::find_if(G[g[e]].begin(),G[g[e]].end(),[&](const auto&t){return t.c==j;});assert(f!=G[g[e]].end());P.push_back(f-G[g[e]].begin());coords.push_back(H.get(mat(F[E[e]].c,j)).second);}
   for(unsigned u=0;u<128;u++)for(unsigned j=0;j<P.size();j++)pack[e][u]|=(u>>P[j]&1)<<(off+j);
  }
  std::array<uint32_t,1024> cov{};std::array<std::array<unsigned,4>,32> oc{};
  std::array<const Case*,4> N{};for(unsigned j=0;j<4;j++)N[j]=&native_case(foot[O[j]]);
  uint32_t high=0;
  for(unsigned j=0;j<32;j++)if(universe>>j&1){
   unsigned u=0;for(unsigned p=0;p<coords.size();p++)u|=(__builtin_popcount(j&coords[p])&1)<<p;cov[u]|=uint32_t(1)<<j;if(u)high|=uint32_t(1)<<j;
   for(unsigned v=0;v<4;v++)if(foot[O[v]])oc[j][v]=__builtin_popcount(j&H.get(mat(F[O[v]].c,__builtin_ctz(foot[O[v]]))).second)&1;
  }
  auto ext=[&](Atom x,Four &G)->bool{
   auto f=localized.find(x);if(f==localized.end())return true;const auto [e,z]=f->second;
   if(eind[e]>=0)return !(nat[z]>>g[eind[e]]&1);
   return (G[oind[e]]&=~nat[z])!=0;
  };
  auto native=[&](const L7&Q,unsigned p,Four &G)->bool{
   unsigned raw=0;for(unsigned e=0;e<3;e++){const U x=Q[E[e]];if(res[g[e]][x])return false;raw|=pack[e][word[g[e]][x]];}
   if(!(cov[raw]>>p&1))return false;
   for(unsigned o=0;o<4;o++)if(!(G[o]&=N[o]->N[oc[p][o]][Q[O[o]]]))return false;
   return true;
  };
  std::array<std::vector<Tri>,32> domain;
  for(unsigned n=0;n<atlas.size();n++){
   const auto &Q=atlas[n];bool ok=true;unsigned raw=0;
   for(unsigned e=0;e<3;e++){
    const U x=Q[E[e]];if(res[g[e]][x]){ok=false;break;}
    raw|=pack[e][word[g[e]][x]];
   }
   if(!ok||!(cov[raw]&high))continue;++b0;
   for(uint32_t v=cov[raw]&high;v;v&=v-1){
    const unsigned p=__builtin_ctz(v);Four M{};bool ok=true;
    for(unsigned o=0;o<4;o++){M[o]=N[o]->N[oc[p][o]][Q[O[o]]];if(!M[o]){ok=false;break;}}
    if(!ok)continue;++b1;
    if(lit[n].empty())lit[n]=ordered(Q);
    for(auto X:lit[n]){
     auto H=M;bool ok=true;for(Atom x:X)if(!ext(x,H)){ok=false;break;}
     if(ok){domain[p].push_back({X,H});++b2;}
    }
   }
  }
  for(auto &V:domain){std::sort(V.begin(),V.end());V.erase(std::unique(V.begin(),V.end(),[](auto &a,auto &b){return a.P==b.P&&a.G==b.G;}),V.end());}
  std::array<std::array<std::vector<unsigned>,3>,32> index;
  for(unsigned p=1;p<32;p++)if(!domain[p].empty())for(unsigned j=0;j<3;j++){
   auto &O=index[p][j];O.reserve(domain[p].size());for(unsigned u=0;u<domain[p].size();u++)O.push_back(u);
   if(j)std::sort(O.begin(),O.end(),[&](unsigned a,unsigned b){return domain[p][a].P[j]<domain[p][b].P[j];});
  }
  std::cout<<id<<' '<<g[0]<<' '<<g[1]<<' '<<g[2];W localyes=0;
  for(W enc:charts){
   ++nchart;
   struct Node{unsigned p;std::array<unsigned,3> S;};
   std::vector<Node> V;Node U{};bool has_low=false;
   for(unsigned j=0;j<6;j++){
    Node X;X.p=enc>>(5*j)&31;assert(X.p);unsigned h=0;
    for(unsigned s=triangles[j];s;s&=s-1)X.S[h++]=__builtin_ctz(s);assert(h==3);
    if(high>>X.p&1)V.push_back(X);else{assert(!has_low);has_low=true;U=X;}
   }
   assert(V.size()>=5);
   std::sort(V.begin(),V.end(),[&](auto &a,auto &b){return domain[a.p].size()<domain[b.p].size();});
   auto goodatom=[](Atom x,const std::array<Atom,9>&D,unsigned j)->bool{
    for(unsigned k=0;k<9;k++)if(j!=k&&D[k]){
     if(x==D[k])return false;
     // Exact predecessor flip cuts: the only non-separated pair allowed
     // by the post-F164 live code table is handled permissively here.
    }
    return true;
   };
   auto finish=[&](std::array<Atom,9> D,Four G)->bool{
    if(has_low){
     std::array<Atom,3>P{};unsigned missing=0,s0=0;
     for(unsigned j=0;j<3;j++){P[j]=D[U.S[j]];if(!P[j]){++missing;s0=j;}}
     assert(missing<=1);
     auto test=[&](std::array<Atom,3> C,Four H)->bool{++ntest;return native(add_raw(C),U.p,H);};
     if(!missing){Label L{};for(auto p:P){auto z=lab(p);for(unsigned j=0;j<3;j++)L[j]^=z[j];}if(L!=Label{}||!test(P,G))return false;}
     else{
      Label L{};for(auto p:P)if(p){auto z=lab(p);for(unsigned j=0;j<3;j++)L[j]^=z[j];}
      for(Atom x:fiber(L)){
       ++nfiber;
       if(!goodatom(x,D,U.S[s0]))continue;auto H=G;if(!ext(x,H))continue;P[s0]=x;
       if(test(P,H))return true;
      }
      return false;
     }
    }
    return true;
   };
   unsigned all=(1u<<V.size())-1;
   auto go=[&](auto &self,unsigned pending,std::array<Atom,9> D,Four G)->bool{
    if(!pending)return finish(D,G);
    unsigned best=0,bpos=0,ilo=0,ihi=domain[V[__builtin_ctz(pending)].p].size();best=__builtin_ctz(pending);
    for(unsigned w=pending;w;w&=w-1){
     const unsigned v=__builtin_ctz(w);const auto &S=V[v].S;const unsigned p=V[v].p;
     if(domain[p].empty())return false;
     for(unsigned j=0;j<3;j++)if(D[S[j]]){
      const Atom a=D[S[j]];const auto &I=index[p][j];const auto &R=domain[p];
      const auto lo=std::lower_bound(I.begin(),I.end(),a,[&](unsigned i,Atom x){return R[i].P[j]<x;});
      const auto hi=std::upper_bound(lo,I.end(),a,[&](Atom x,unsigned i){return x<R[i].P[j];});
      const unsigned sz=hi-lo;if(!sz)return false;
      if(sz<ihi-ilo){best=v;bpos=j;ilo=lo-I.begin();ihi=hi-I.begin();}
     }
    }
    const auto &v=V[best];const auto &I=index[v.p][bpos];const auto &R=domain[v.p];
    for(unsigned i=ilo;i<ihi;i++){
     const auto&T=R[I[i]];auto D0=D;auto G0=G;bool ok=true;
     for(unsigned j=0;j<3;j++){
      auto &u=D0[v.S[j]];const auto x=T.P[j];
      if(u&&u!=x){ok=false;break;}
      if(!u){if(!goodatom(x,D0,v.S[j])){ok=false;break;}u=x;}
     }
     if(!ok)continue;
     for(unsigned j=0;j<4;j++)if(!(G0[j]&=T.G[j])){ok=false;break;}
     if(ok&&self(self,pending^(1u<<best),D0,G0))return true;
    }
    return false;
   };
   const bool ok=go(go,all,{},Four{~W(0),~W(0),~W(0),~W(0)});
   if(ok){std::cout<<' '<<enc;++localyes;}else ++noch;
  }
  std::cout<<'\n'<<std::flush;++total;no+=!localyes;
 }
 std::cerr<<"tuples "<<total<<" excluded "<<no<<" charts "<<nchart<<" chart negatives "<<noch<<" full native low evaluations "<<ntest<<" exact rankone fiber members tested "<<nfiber<<" full atlas eligible "<<b0<<" exact full covariances "<<b1<<" ordered literal triples "<<b2<<" incomplete "<<skip<<'\n';
}
