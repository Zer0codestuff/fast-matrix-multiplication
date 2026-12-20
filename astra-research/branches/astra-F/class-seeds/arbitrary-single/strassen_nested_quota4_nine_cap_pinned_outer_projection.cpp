// A necessary trace filter: subtract the duplicated class representative from a
// through-anchor affine square, leaving rank at most three. Restrict its outer
// rows/columns to subspaces that annihilate all four unoccupied outer leaves.
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#ifndef REMAINDER_RANK
#define REMAINDER_RANK 3
#endif
constexpr unsigned Limit=REMAINDER_RANK;
using U=uint16_t;using W=uint64_t;
struct R{unsigned a,b,c;};
std::array<R,7> F;
std::array<std::array<R,7>,36> G;
std::array<unsigned,65536> LA,RA;
struct Lin{std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 unsigned get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if(x>>z&1){assert(A[z]);x^=A[z];y^=T[z];}return y;}
};
U mat(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
unsigned occ(unsigned a,unsigned b){unsigned s=0;for(unsigned e=0;e<7;e++)s|=((__builtin_popcount(F[e].a&a)&1)&&(__builtin_popcount(F[e].b&b)&1))<<e;return s;}
unsigned ct(unsigned a,unsigned c){unsigned x=0;for(unsigned j=0;j<4;j++)x|=(__builtin_popcount((a>>(4*j)&15)&c)&1)<<j;return x;}
struct Rectangle{std::array<unsigned,4>C{};std::array<U,4>X{};};
struct Group{unsigned side,n=0;std::array<unsigned,15>C{};std::array<U,15>X{};};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 for(auto &t:F)std::cin>>t.a>>t.b>>t.c;
 unsigned n;std::cin>>n;assert(n==36);for(auto &g:G)for(auto &t:g)std::cin>>t.a>>t.b>>t.c;
 for(unsigned M=0;M<65536;M++)for(unsigned x=1;x<16;x++){
  unsigned y=0,z=0;for(unsigned j=0;j<4;j++){
   if(x>>j&1)y^=(M>>(4*j))&15;
   z|=(__builtin_popcount(x&((M>>(4*j))&15))&1)<<j;
  }
  if(!y)LA[M]|=1<<x;if(!z)RA[M]|=1<<x;
 }
 unsigned i,j,a,b,c,d,ell;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,no=0,b0=0,b1=0,b2=0;
 while(std::cin>>i>>j>>a>>b>>c>>d>>ell>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  W cand;std::cin>>cand;assert(cand);
  Lin H;
  for(unsigned e=0;e<7;e++)for(unsigned p=foot[e];p;p&=p-1)H.add(mat(F[e].c,__builtin_ctz(p)),1<<H.r);
  assert(H.r==5&&E[0]<E[1]&&E[1]<E[2]&&foot[E[0]]&&foot[E[1]]&&foot[E[2]]);
  const unsigned Ebits=(1<<E[0])|(1<<E[1])|(1<<E[2]);
  std::vector<Group> groups;
  for(unsigned side=0;side<2;side++)for(unsigned x=1;x<16;x++){
   Lin B;Group Q;Q.side=side;
   for(unsigned z=1;z<16;z++){
    const unsigned p=occ(side?z:x,side?x:z);
    if(p&~Ebits)continue;
#ifndef INDEPENDENT_DENSE
    if(!B.add(z))continue;
#endif
    unsigned s=0;for(unsigned j=0;j<3;j++)s|=(p>>E[j]&1)<<j;
    Q.C[Q.n]=s; Q.X[Q.n]=mat(ct(a,side?z:x),ct(b,side?x:z));++Q.n;
   }
   if(Q.n>0)groups.push_back(Q);
  }
#ifdef TILED
  std::array<unsigned,4> empty{};unsigned rr=0;
  for(unsigned e=0;e<7;e++)if(!(Ebits>>e&1))empty[rr++]=e;
  assert(rr==4);
  std::vector<Rectangle> Rect;
  for(unsigned t=0;t<16;t++)if(__builtin_popcount(t)==2){
   Lin A,B;std::vector<unsigned> X,Y;
   for(unsigned u=1;u<16;u++){
    bool okA=true,okB=true;
    for(unsigned e=0;e<4;e++)if(t>>e&1){if(__builtin_popcount(u&F[empty[e]].a)&1)okA=false;}else{if(__builtin_popcount(u&F[empty[e]].b)&1)okB=false;}
    if(okA&&A.add(u))X.push_back(u);
    if(okB&&B.add(u))Y.push_back(u);
   }
   assert(X.size()==2&&Y.size()==2);
   Rectangle Z;
   for(unsigned u=0;u<2;u++)for(unsigned v=0;v<2;v++){
    unsigned m=occ(X[u],Y[v]);assert(!(m&~Ebits));
    for(unsigned k=0;k<3;k++)Z.C[2*u+v]|=(m>>E[k]&1)<<k;
    Z.X[2*u+v]=mat(ct(a,X[u]),ct(b,Y[v]));
   }
   Rect.push_back(Z);
  }
#endif
  // More restrictions first. On zero signatures the remaining term has rank <=1, but
  // its columns/rows may still reduce the common annihilating functional for the group.
  auto groupkey=[](const Group&Q){unsigned z=0;for(unsigned j=0;j<Q.n;j++)z+=Q.C[j]?1:0;return std::tuple(z,Q.n);};
  std::sort(groups.begin(),groups.end(),[&](const Group&A,const Group&B){return groupkey(A)>groupkey(B);});
  std::array<std::array<std::vector<U>,128>,3>L;
  std::array<std::vector<unsigned>,3>cols;
  for(unsigned e=0;e<3;e++){
   std::vector<unsigned> idx;
   for(unsigned p=foot[E[e]];p;p&=p-1){const auto j=__builtin_ctz(p);unsigned k=0;while(k<7&&G[g[e]][k].c!=j)++k;assert(k<7);idx.push_back(k);cols[e].push_back(H.get(mat(F[E[e]].c,j)));}
   for(unsigned w=0;w<128;w++){
    unsigned z=0;for(unsigned j=0;j<idx.size();j++)z|=(w>>idx[j]&1)<<j;
    U M=0;for(unsigned j=0;j<7;j++)if(w>>j&1)M^=mat(G[g[e]][j].a,G[g[e]][j].b);
    L[e][z].push_back(M);
   }
  }
  W kept=0;
  for(W v=cand;v;v&=v-1){
   const unsigned p=__builtin_ctzll(v);assert(0<p&&p<32);
   std::array<unsigned,3> sel{};
   for(unsigned e=0;e<3;e++)for(unsigned j=0;j<cols[e].size();j++)sel[e]|=(__builtin_popcount(p&cols[e][j])&1)<<j;
   bool ok=false;
   for(U x:L[0][sel[0]])for(U y:L[1][sel[1]])for(U z:L[2][sel[2]]){
    ++b0;
    const std::array<U,8>M{0,x,y,U(x^y),z,U(x^z),U(y^z),U(x^y^z)};
    bool accept=true;
    for(auto &Q:groups){
#ifdef INDEPENDENT_DENSE
     Lin span;
     for(unsigned k=0;k<Q.n&&span.r<=Limit;k++){
      U B=M[Q.C[k]]^Q.X[k];
      for(unsigned j=0;j<4;j++){
       unsigned v=0;
       if(Q.side)v=(B>>(4*j))&15;
       else for(unsigned l=0;l<4;l++)v|=(B>>(4*l+j)&1)<<l;
       span.add(v);
      }
     }
     if(span.r>Limit){accept=false;break;}
#else
     unsigned annihilates=65534;
     const auto &Tbl=Q.side?RA:LA;
     for(unsigned k=0;k<Q.n&&annihilates;k++)annihilates&=Tbl[M[Q.C[k]]^Q.X[k]];
     if(__builtin_popcount(annihilates)<(1u<<(4-Limit))-1){accept=false;break;}
#endif
    }
#ifdef TILED
    if(accept)for(auto &R:Rect){
     std::array<U,4> X;
     for(unsigned j=0;j<4;j++)X[j]=M[R.C[j]]^R.X[j];
     Lin H;for(unsigned i=0;i<2&&H.r<=Limit;i++)for(unsigned j=0;j<4&&H.r<=Limit;j++)H.add(((X[2*i]>>(4*j))&15)|(((X[2*i+1]>>(4*j))&15)<<4));
     if(H.r>Limit){accept=false;break;}
    }
#endif
    if(accept){ok=true;goto done;}
   }
   done:if(ok)kept|=W(1)<<p;
  }
  ++total;no+=!kept;b1+=__builtin_popcountll(cand);b2+=__builtin_popcountll(kept);
  std::cout<<i<<' '<<j<<' '<<g[0]<<' '<<g[1]<<' '<<g[2]<<' '<<cand<<' '<<kept<<'\n';
 }
 std::cerr<<"gauge tuples "<<total<<" none "<<no<<" covariances before "<<b1<<" after "<<b2<<" candidate block combinations "<<b0<<'\n';
}
