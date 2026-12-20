#ifndef STRASSEN_Q5_RANK4_PENCIL_HPP
#define STRASSEN_Q5_RANK4_PENCIL_HPP
#include <array>
#include <cstdint>
#include <vector>
#include <cassert>
#include <algorithm>
namespace p4 {
using W=uint64_t;
struct R {std::array<unsigned,8>b{};unsigned r=0;
 void add(unsigned x){while(x){const unsigned j=31-__builtin_clz(x);if(!b[j]){b[j]=x;++r;return;}x^=b[j];}}
 bool has(unsigned x) const {while(x){unsigned j=31-__builtin_clz(x);if(!b[j])return false;x^=b[j];}return true;}
};
inline unsigned parity(unsigned x){return __builtin_popcount(x)&1;}
inline W dy(unsigned a,unsigned b){W t=0;for(;a;a&=a-1)t|=W(b)<<(8*__builtin_ctz(a));return t;}
inline W tr(W a){W t=(a^(a>>7))&0x00aa00aa00aa00aaULL;a^=t^(t<<7);t=(a^(a>>14))&0x0000cccc0000ccccULL;a^=t^(t<<14);t=(a^(a>>28))&0x00000000f0f0f0f0ULL;return a^t^(t<<28);}
inline R base(W A){R B;for(;A;A>>=8)B.add(A&255);return B;}
inline bool join(W A,W B,unsigned maxr){R X;for(;A;A>>=8)X.add(A&255);for(;B;B>>=8){X.add(B&255);if(X.r>maxr)return false;}return X.r<=maxr;}
inline unsigned rank(W A){return base(A).r;}
struct T {W a=0,at=0;unsigned r=0;T(W A):a(A),at(tr(A)),r(rank(A)){} };
inline bool tight(W M,W N,W Mt,W Nt,bool strong){
 // Exact when rank M=rank N=4. We need C, rank C≤2, and ranks of M+C and N+C≤2.
 const auto X=base(Nt),Y=base(N);
 unsigned nu=0;std::array<unsigned,4> U{},V{};
 std::array<unsigned,256> Ui{},Vi{};Ui.fill(16);Vi.fill(16);Ui[0]=Vi[0]=0;
 std::array<unsigned,16> Uv{0},Vv{0};
 std::vector<unsigned> in_u,in_v;
 for(unsigned j=0;j<8;j++){
  const unsigned a=Mt>>(8*j)&255;
  if(Ui[a]<16)continue;
  U[nu]=a;
  for(unsigned k=0;k<(1u<<nu);k++){unsigned v=Uv[k]^a;Ui[v]=k+(1u<<nu);Uv[Ui[v]]=v;}
  ++nu;
 }
 assert(nu==4);
 for(unsigned j=0;j<8;j++)for(unsigned u=Ui[Mt>>(8*j)&255];u;u&=u-1)V[__builtin_ctz(u)]|=1u<<j;
 for(unsigned k=1;k<16;k++){
  const unsigned b=Vv[k&(k-1)]^V[__builtin_ctz(k)];
  assert(Vi[b]==16);Vi[b]=k;Vv[k]=b;
  if(X.has(Uv[k]))in_u.push_back(k);
  if(Y.has(b))in_v.push_back(k);
 }
 if(in_u.size()<3||in_v.size()<3)return false;
 if(!strong)return true;
 for(unsigned a:in_u)for(unsigned b:in_u)if(a<b&&(a^b)>b)
  for(unsigned c:in_v)for(unsigned d:in_v)if(c<d&&(c^d)>d){
   std::array<unsigned,4>D{};D[parity(c&a)+2*parity(c&b)]=c;D[parity(d&a)+2*parity(d&b)]=d;
   D[parity((c^d)&a)+2*parity((c^d)&b)]=c^d;
   if(!D[1]||!D[2])continue;
   W C=dy(Uv[a],Vv[D[1]])^dy(Uv[b],Vv[D[2]]);
   assert(rank(M^C)==2);
   if(rank(N^C)==2)return true;
  }
 return false;
}
inline bool possible(const T&A,const T&B,bool strong){
 if(!A.a||!B.a)return A.r+B.r<=4;
 const unsigned r=rank(A.a^B.a);if(r>4)return false;
 if(A.r==4&&B.r==4)return tight(A.a,B.a,A.at,B.at,strong);
 if(!join(A.a,B.a,6)||!join(A.at,B.at,6))return false;
 // Rank triangle: if M+N is tight too, pivot on that word.
 if(r==4&&A.r==4)return tight(A.a,A.a^B.a,A.at,A.at^B.at,strong);
 if(r==4&&B.r==4)return tight(B.a,A.a^B.a,B.at,A.at^B.at,strong);
 return true;
}
}
#endif
