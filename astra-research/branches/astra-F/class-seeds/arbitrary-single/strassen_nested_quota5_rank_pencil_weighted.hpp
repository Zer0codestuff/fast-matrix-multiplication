#ifndef STRASSEN_Q5_RANK_PENCIL_WEIGHTED_HPP
#define STRASSEN_Q5_RANK_PENCIL_WEIGHTED_HPP
#include "strassen_nested_quota5_rank4_pencil.hpp"
namespace pw {
using p4::W; using p4::T;
inline bool tight(W M,W N,W Mt,W Nt,unsigned m,unsigned n,unsigned cap){
 assert(cap>0&&cap<=2&&m>=cap&&n>=cap);
 const auto X=p4::base(Nt),Y=p4::base(N);
 unsigned nu=0;std::array<unsigned,8> V{};
 std::array<unsigned,256> Ui{},Uv{},Vv{};Ui.fill(256);Ui[0]=0;
 std::vector<unsigned> in_u,in_v;
 for(unsigned j=0;j<8;j++){
  const unsigned a=Mt>>(8*j)&255;
  if(Ui[a]<256)continue;
  for(unsigned k=0;k<(1u<<nu);k++){unsigned v=Uv[k]^a;Ui[v]=k+(1u<<nu);Uv[Ui[v]]=v;}
  ++nu;
 }
 assert(nu==m);
 for(unsigned j=0;j<8;j++)for(unsigned u=Ui[Mt>>(8*j)&255];u;u&=u-1)V[__builtin_ctz(u)]|=1u<<j;
 for(unsigned k=1;k<(1u<<m);k++){
  const unsigned b=Vv[k&(k-1)]^V[__builtin_ctz(k)];Vv[k]=b;
  if(X.has(Uv[k]))in_u.push_back(k);
  if(Y.has(b))in_v.push_back(k);
 }
 if(cap==1){
  for(unsigned a:in_u)for(unsigned b:in_v)if(p4::parity(a&b)){
   if(p4::rank(N^p4::dy(Uv[a],Vv[b]))<=n-1)return true;
  }
  return false;
 }
 for(unsigned a:in_u)for(unsigned b:in_u)if(a<b&&(a^b)>b)
  for(unsigned c:in_v)for(unsigned d:in_v)if(c<d&&(c^d)>d){
   std::array<unsigned,4>D{};D[p4::parity(c&a)+2*p4::parity(c&b)]=c;D[p4::parity(d&a)+2*p4::parity(d&b)]=d;
   D[p4::parity((c^d)&a)+2*p4::parity((c^d)&b)]=c^d;
   if(!D[1]||!D[2])continue;
   W C=p4::dy(Uv[a],Vv[D[1]])^p4::dy(Uv[b],Vv[D[2]]);
   assert(p4::rank(M^C)==m-2);
   if(p4::rank(N^C)==n-2)return true;
  }
 return false;
}
inline bool possible(const T&A,const T&B,unsigned w,unsigned v,unsigned z){
 assert(A.r<=w&&B.r<=v&&w+v>=z&&w+z>=v&&v+z>=w&&!((w+v+z)&1));
 const W u=A.a^B.a;const unsigned r=p4::rank(u);
 if(r>z)return false;
 const unsigned a=(w+z-v)/2,b=(v+z-w)/2,c=(w+v-z)/2,g=a+b+c;
 if(g<8&&(!p4::join(A.a,B.a,g)||!p4::join(A.at,B.at,g)))return false;
 if(c==0||a==0||b==0)return true; // Other weights and span already suffice when one color is absent.
 if(A.r==w&&B.r==v&&c<=2)return tight(A.a,B.a,A.at,B.at,w,v,c);
 if(A.r==w&&r==z&&a<=2)return tight(A.a,u,A.at,A.at^B.at,w,z,a);
 if(B.r==v&&r==z&&b<=2)return tight(B.a,u,B.at,A.at^B.at,v,z,b);
 return true;
}
}
#endif
