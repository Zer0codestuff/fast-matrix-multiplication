// A 12x8 (or 8x12) tile keeps three heavy outer leaves and relaxes a fourth
// to an arbitrary inner block. The exact rank-completion minimum is tested.
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint16_t;using W=uint64_t;
struct R{unsigned a,b,c;};
std::array<R,7> F;
std::array<std::array<R,7>,36> G;
struct Lin{std::array<unsigned,16>A{},T{};unsigned r=0;
 bool add(unsigned x,unsigned y=0){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;T[t]=y;r++;return true;}x^=A[t];y^=T[t];}return false;}
 unsigned get(unsigned x) const{unsigned y=0;for(int z=15;z>=0;z--)if(x>>z&1){assert(A[z]);x^=A[z];y^=T[z];}return y;}
};
U mat(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)if(a>>i&1)m|=b<<(4*i);return m;}
unsigned occ(unsigned a,unsigned b){unsigned s=0;for(unsigned e=0;e<7;e++)s|=((__builtin_popcount(F[e].a&a)&1)&&(__builtin_popcount(F[e].b&b)&1))<<e;return s;}
struct Rect{std::array<unsigned,6>C{};unsigned a,b;bool free;};
int minimum(const Rect&R,const std::array<U,8>&X){
 Lin A,B,C;const unsigned mask=((1<<(4*R.b))-1)^15;
 for(unsigned i=0;i<R.a;i++)for(unsigned k=0;k<4;k++){
  unsigned w=0;for(unsigned j=0;j<R.b;j++)w|=(X[R.C[i*R.b+j]]>>(4*k)&15)<<(4*j);
  if(!R.free)A.add(w);else{
   if(i){A.add(w);C.add(w&mask);}B.add(w&mask);
  }
 }
 return A.r+B.r-C.r;
}
std::vector<unsigned> axes(unsigned s,bool left,unsigned free){
 std::vector<unsigned> P;Lin H;std::vector<unsigned> A;
 for(unsigned w=1;w<16;w++){
  bool ok=true;for(unsigned j=0;j<7;j++)if((s>>j&1) && (__builtin_popcount(w&(left?F[j].a:F[j].b))&1)){ok=false;break;}
  if(ok)A.push_back(w);
 }
 const unsigned v=left?F[free].a:F[free].b;
 for(unsigned w:A)if(__builtin_popcount(w&v)&1){assert(H.add(w));P.push_back(w);break;}
 for(unsigned w:A)if(!(__builtin_popcount(w&v)&1) && H.add(w))P.push_back(w);
 assert(P.size()==(4-__builtin_popcount(s)));return P;
}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 for(auto &t:F)std::cin>>t.a>>t.b>>t.c;
 unsigned n;std::cin>>n;assert(n==36);for(auto &g:G)for(auto &t:g)std::cin>>t.a>>t.b>>t.c;
 std::map<unsigned,std::vector<unsigned>> codes;unsigned nc;std::cin>>nc;assert(nc==5);for(unsigned j=0;j<nc;j++){unsigned c,nc;std::cin>>c>>nc;auto &T=codes[c];for(unsigned v=0;v<nc;v++){unsigned u;std::cin>>u;assert(__builtin_popcount(u)==3);T.push_back(u);}}
 unsigned i;std::array<unsigned,3>E,g;std::array<unsigned,7>foot;W total=0,b0=0,b1=0,b2=0,no=0,yes=0;
 while(std::cin>>i>>E[0]>>E[1]>>E[2]>>foot[0]>>foot[1]>>foot[2]>>foot[3]>>foot[4]>>foot[5]>>foot[6]>>g[0]>>g[1]>>g[2]){
  W cand,r4;unsigned ns;std::cin>>cand>>r4>>ns;assert(cand&&ns);
  std::vector<std::pair<unsigned,std::vector<W>>> charts;W union0=0;
  for(unsigned j=0;j<ns;j++){
   unsigned c,n;std::cin>>c>>n;std::vector<W> U(n);
   for(W &u:U){std::cin>>u;for(unsigned j=0;j<codes.at(c).size();j++)union0|=W(1)<<(u>>(5*j)&31);}
   charts.emplace_back(c,std::move(U));
  }
  assert(!(union0&~cand) && !(union0&1));cand=union0;
  Lin H;for(unsigned e=0;e<7;e++)for(unsigned p=foot[e];p;p&=p-1)H.add(mat(F[e].c,__builtin_ctz(p)),1<<H.r);assert(H.r==5);
  const unsigned Ebits=(1<<E[0])|(1<<E[1])|(1<<E[2]);
  std::vector<Rect> RR;
  for(unsigned l=0;l<7;l++)if(!(Ebits>>l&1)){
   const unsigned kill=(127^Ebits)^(1<<l);assert(__builtin_popcount(kill)==3);
   for(unsigned sub=kill;sub;sub=(sub-1)&kill)if(sub!=kill){
    const auto A=axes(sub,true,l),B=axes(kill^sub,false,l);Rect Q;Q.a=A.size();Q.b=B.size();Q.free=(occ(A[0],B[0])>>l&1);assert(Q.a*Q.b==6);
    for(unsigned a=0;a<Q.a;a++)for(unsigned b=0;b<Q.b;b++){
     const unsigned m=occ(A[a],B[b]);assert(!(m&kill));assert((m>>l&1)==(Q.free && !a && !b));
     for(unsigned k=0;k<3;k++)Q.C[a*Q.b+b]|=(m>>E[k]&1)<<k;
    }
    RR.push_back(Q);
   }
  }
  assert(RR.size()==24);
  std::sort(RR.begin(),RR.end(),[](auto &a,auto &b){return a.free<b.free;});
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
  unsigned allowed=0;
  for(W v=cand;v;v&=v-1){
   const unsigned p=__builtin_ctzll(v);assert(0<p&&p<32);
   std::array<unsigned,3> sel{};
   for(unsigned e=0;e<3;e++)for(unsigned j=0;j<cols[e].size();j++)sel[e]|=(__builtin_popcount(p&cols[e][j])&1)<<j;
   bool hit=false;
   for(U x:L[0][sel[0]])for(U y:L[1][sel[1]])for(U z:L[2][sel[2]]){
    ++b0;
    const std::array<U,8>M{0,x,y,U(x^y),z,U(x^z),U(y^z),U(x^y^z)};
    bool ok=true;for(const auto &q:RR){++b1;if(minimum(q,M)>3){ok=false;break;}}
    if(ok){hit=true;goto done;}
   }
   done:++b2;if(hit)allowed|=1u<<p;
  }
  for(auto [code,L]:charts){
   const auto &T=codes.at(code);std::cout<<i<<' '<<g[0]<<' '<<g[1]<<' '<<g[2]<<' '<<code;
   for(W enc:L){
    ++total;
    bool ok=true;for(unsigned j=0;j<T.size();j++)if(!(allowed>>(enc>>(5*j)&31)&1)){ok=false;break;}
    if(ok){std::cout<<' '<<enc;++yes;}else ++no;
   }
   std::cout<<'\n';
  }
 }
 std::cerr<<"maps "<<total<<" block scans "<<b0<<" exact rank completions "<<b1<<" covariance charts "<<b2<<" negative "<<no<<" positive "<<yes<<'\n';
}
