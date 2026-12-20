// Pin the code17 literal center from a rank3 native correction with a
// rank-two covector on the 8-slot rectangle. Keep exact full-native masks.
#include "strassen_nested_rank3_triplet_atlas.hpp"
#include <array>
#include <unordered_map>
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
int main(int argc,char**argv){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);if(argc!=3)return 1;
 for(auto &t:F)std::cin>>t.a>>t.b>>t.c;
 Lin OW;for(auto &t:F)assert(OW.add(mat(t.a,t.b)));for(unsigned u=0;u<65536;u++)rel[u]=OW.get(u).first;
 rc3::load({"strassen_nested_quota3_rank3_outer_profile_wide_r1.txt","strassen_nested_quota3_rank3_outer_profile_wide_r2.txt","strassen_nested_quota3_rank3_outer_profile_wide_r3.txt"});
 unsigned n;std::cin>>n;assert(n==36);for(auto &g:G)for(auto &t:g)std::cin>>t.a>>t.b>>t.c;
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
 assert(atlas.size()==209197);
 std::vector<std::vector<unsigned>> atom_cache(atlas.size());std::vector<bool> computed(atlas.size());
 std::ifstream I(argv[2]);unsigned id;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,no=0,b0=0,b1=0,b2=0,nchart=0,noch=0,skip=0,unanchored=0,ncent=0,ntile=0;
 while(I>>id>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  unsigned ns;I>>ns;assert(ns);std::vector<uint32_t> charts(ns);uint32_t universe=0;for(auto &u:charts){I>>u;assert(__builtin_popcount(u)==4);universe|=u;}
  Lin H;std::array<unsigned,4> O;for(unsigned e=0,j=0;e<7;e++)if(std::find(E.begin(),E.end(),e)==E.end())O[j++]=e;
  for(unsigned e=0;e<7;e++)for(unsigned p=foot[e];p;p&=p-1)H.add(mat(F[e].c,__builtin_ctz(p)),1<<H.r);assert(H.r==5);
  std::array<std::array<U,128>,3> pack{};std::vector<unsigned> coords;
  for(unsigned e=0;e<3;e++){
   unsigned off=coords.size();std::vector<unsigned>P;
   for(unsigned p=foot[E[e]];p;p&=p-1){const auto j=__builtin_ctz(p);auto f=std::find_if(G[g[e]].begin(),G[g[e]].end(),[&](const auto&t){return t.c==j;});assert(f!=G[g[e]].end());P.push_back(f-G[g[e]].begin());coords.push_back(H.get(mat(F[E[e]].c,j)).second);}
   for(unsigned u=0;u<128;u++)for(unsigned j=0;j<P.size();j++)pack[e][u]|=(u>>P[j]&1)<<(off+j);
  }
  std::array<uint32_t,1024> cov{};std::array<std::array<unsigned,4>,32> oc{};
  std::array<const Case*,4> N{};for(unsigned j=0;j<4;j++)N[j]=&native_case(foot[O[j]]);
  for(unsigned j=0;j<32;j++)if(universe>>j&1){
   unsigned u=0;for(unsigned p=0;p<coords.size();p++)u|=(__builtin_popcount(j&coords[p])&1)<<p;cov[u]|=uint32_t(1)<<j;
   for(unsigned v=0;v<4;v++)if(foot[O[v]])oc[j][v]=__builtin_popcount(j&H.get(mat(F[O[v]].c,__builtin_ctz(foot[O[v]]))).second)&1;
  }
  unsigned line=0;while(line<3&&rc3::Lines[line]!=E)++line;assert(line<3);
  const unsigned Ebits=(1<<E[0])|(1<<E[1])|(1<<E[2]);
  const unsigned local=foot[E[0]]|foot[E[1]]|foot[E[2]];assert(__builtin_popcount(local)==3);
  const unsigned a=__builtin_ctz(local),b=__builtin_ctz(local&(local-1));assert((a^b)==(31-__builtin_clz(local)));
  std::array<std::array<unsigned,2>,2> Co;
  for(unsigned j=0;j<2;j++){Co[j][0]=H.get(mat(F[E[j]].c,a)).second;Co[j][1]=H.get(mat(F[E[j]].c,b)).second;}
  uint32_t high=0;
  for(uint32_t q=universe;q;q&=q-1){const unsigned p=__builtin_ctz(q);const unsigned a=(__builtin_popcount(p&Co[0][0])&1)|((__builtin_popcount(p&Co[0][1])&1)<<1),b=(__builtin_popcount(p&Co[1][0])&1)|((__builtin_popcount(p&Co[1][1])&1)<<1);if(a&&b&&a!=b)high|=uint32_t(1)<<p;}
  std::array<std::unordered_map<unsigned,std::vector<Four>>,32> domain;
  if(high)for(unsigned n=0;n<atlas.size();n++){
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
    if(!computed[n]){atom_cache[n]=atoms(Q);computed[n]=true;}
    for(unsigned x:atom_cache[n]){domain[p][x].push_back(M);++b2;}
   }
  }
  for(auto &P:domain)for(auto &[x,Q]:P){std::sort(Q.begin(),Q.end());Q.erase(std::unique(Q.begin(),Q.end()),Q.end());}
  std::vector<Tile> RR;
  for(unsigned k=1;k<128;k++)if(__builtin_popcount(k)==2 && !(k&Ebits)){
   const unsigned r=127^(Ebits|k);assert(__builtin_popcount(r)==2);
   Tile Q;std::vector<unsigned>A,B;Lin LA,LB;
   for(unsigned u=1;u<16;u++){
    bool aa=true,bb=true;
    for(unsigned j=0;j<7;j++){
     if((k>>j&1)&&(__builtin_popcount(u&F[j].a)&1))aa=false;
     if((r>>j&1)&&(__builtin_popcount(u&F[j].b)&1))bb=false;
    }
    if(aa&&LA.add(u))A.push_back(u);
    if(bb&&LB.add(u))B.push_back(u);
   }
   assert(A.size()==2&&B.size()==2);Q.A={A[0],A[1]};Q.B={B[0],B[1]};
   for(unsigned a=0;a<2;a++)for(unsigned b=0;b<2;b++){
    const unsigned mask=occ(A[a],B[b]);assert(!(mask&~Ebits));
    for(unsigned v=0;v<3;v++)Q.C[a*2+b]|=(mask>>E[v]&1)<<v;
   }
   RR.push_back(Q);
  }
  assert(RR.size()==6);
  using Tiles=std::array<W,6>;
  std::array<std::vector<Tiles>,32> V;
  std::array<std::array<std::vector<U>,128>,3>L;
  std::array<std::vector<unsigned>,3>cols;
  for(unsigned e=0;e<3;e++){
   std::vector<unsigned> idx;
   for(unsigned p=foot[E[e]];p;p&=p-1){const auto j=__builtin_ctz(p);unsigned k=0;while(k<7&&G[g[e]][k].c!=j)++k;assert(k<7);idx.push_back(k);cols[e].push_back(H.get(mat(F[E[e]].c,j)).second);}
   for(unsigned w=0;w<128;w++){
    unsigned z=0;for(unsigned j=0;j<idx.size();j++)z|=(w>>idx[j]&1)<<j;
    U M=0;for(unsigned j=0;j<7;j++)if(w>>j&1)M^=mat(G[g[e]][j].a,G[g[e]][j].b);
    L[e][z].push_back(M);
   }
  }
  if(high)for(uint32_t v=universe&~high;v;v&=v-1){
   const unsigned p=__builtin_ctz(v);std::array<unsigned,3> sel{};
   for(unsigned e=0;e<3;e++)for(unsigned j=0;j<cols[e].size();j++)sel[e]|=(__builtin_popcount(p&cols[e][j])&1)<<j;
   std::set<Tiles> T;
   for(U x:L[0][sel[0]])for(U y:L[1][sel[1]])for(U z:L[2][sel[2]]){
    const std::array<U,8>M{0,x,y,U(x^y),z,U(x^z),U(y^z),U(x^y^z)};Tiles S{};
    bool ok=true;for(unsigned j=0;j<6;j++){S[j]=tile(M,RR[j]);if(!bound(S[j],3)){ok=false;break;}}
    if(ok && (sel[0]||sel[1]||sel[2]))ok=rc3::covered(line,{x,y,z});
    if(ok)T.insert(S);
   }
   V[p].assign(T.begin(),T.end());
  }
  std::array<std::unordered_map<unsigned,bool>,32> cache;
  auto accept=[&](unsigned p,unsigned x)->bool{
   auto f=cache[p].find(x);if(f!=cache[p].end())return f->second;
   Tiles A;for(unsigned e=0;e<6;e++)A[e]=atom(project(x>>16,RR[e].A),project(x&65535,RR[e].B));
   bool ok=false;
   for(auto &T:V[p]){++ntile;bool z=true;for(unsigned e=0;e<6;e++)if(!bound(T[e]^A[e],2)){z=false;break;}if(z){ok=true;break;}}
   return cache[p].emplace(x,ok).first->second;
  };
  std::cout<<id<<' '<<g[0]<<' '<<g[1]<<' '<<g[2];W localyes=0;
  for(uint32_t c:charts){
   ++nchart;bool ok=false;uint32_t anchored=c&high;
   if(!anchored){++unanchored;ok=true;}
   else{
    unsigned p0=__builtin_ctz(anchored);
    for(uint32_t v=anchored;v;v&=v-1)if(domain[__builtin_ctz(v)].size()<domain[p0].size())p0=__builtin_ctz(v);
    for(auto &[x,Ga]:domain[p0]){
     ++ncent;
     std::vector<const std::vector<Four>*> C{&Ga};
     for(uint32_t v=anchored^(uint32_t(1)<<p0);v;v&=v-1){auto &T=domain[__builtin_ctz(v)];auto g=T.find(x);if(g==T.end())break;C.push_back(&g->second);}
     if(C.size()!=(unsigned)__builtin_popcount(anchored))continue;
     bool low=true;for(uint32_t v=c&~high;v;v&=v-1)if(!accept(__builtin_ctz(v),x)){low=false;break;}
     if(!low)continue;
     std::sort(C.begin(),C.end(),[](auto a,auto b){return a->size()<b->size();});
     auto go=[&](auto &self,unsigned d,Four G)->bool{
      if(d==C.size())return true;
      for(auto q:*C[d]){bool good=true;for(unsigned j=0;j<4;j++)if(!(q[j]&=G[j])){good=false;break;}if(good&&self(self,d+1,q))return true;}
      return false;
     };
     if(go(go,0,Four{~W(0),~W(0),~W(0),~W(0)})){ok=true;break;}
    }
   }
   if(ok){std::cout<<' '<<c;++localyes;}else ++noch;
  }
  std::cout<<'\n'<<std::flush;++total;no+=!localyes;
 }
 std::cerr<<"tuples "<<total<<" excluded "<<no<<" charts "<<nchart<<" chart negatives "<<noch<<" permitted unanchored "<<unanchored<<" physical center joins "<<ncent<<" low-covar signature scans "<<ntile<<" full anchor atlas eligible "<<b0<<" exact anchor covariances "<<b1<<" full rank-decreasing atoms "<<b2<<" incomplete "<<skip<<'\n';
}
