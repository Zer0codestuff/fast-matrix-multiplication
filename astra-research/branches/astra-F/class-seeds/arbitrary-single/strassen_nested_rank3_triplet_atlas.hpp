#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
namespace rc3 {
using U=uint16_t;using W=uint64_t;
struct Span{std::array<unsigned,12>P{};unsigned r=0;bool add(unsigned x){while(x){unsigned i=31-__builtin_clz(x);if(!P[i]){P[i]=x;++r;return true;}x^=P[i];}return false;}};
const std::array<std::array<unsigned,3>,3>Lines={std::array<unsigned,3>{0,1,5},std::array<unsigned,3>{0,2,3},std::array<unsigned,3>{0,4,6}};
std::array<std::vector<std::vector<unsigned>>,5> spaces, GL;
std::array<std::unordered_set<W>,3> projected;
std::unordered_map<W,W> memo;
using Triple=std::array<U,3>;
unsigned linear(const std::vector<unsigned>&M,unsigned x){unsigned y=0;for(unsigned i=0;i<M.size();i++)if(x>>i&1)y^=M[i];return y;}
unsigned parity(unsigned x){return __builtin_popcount(x)&1;}
U mat(unsigned a,unsigned b){U X=0;for(unsigned i=0;i<4;i++)if(a>>i&1)X|=b<<(4*i);return X;}
void makeSpaces(unsigned n){
 for(unsigned s=1;s<(1u<<n);s++){/* dimensions via RREF below */}
 std::vector<unsigned> pivots;
 auto generate=[&](auto &self,unsigned d,unsigned next)->void{
  if(d==0){
   std::vector<unsigned>B;
   auto f=[&](auto &add,unsigned i)->void{
    if(i==pivots.size()){spaces[n].push_back(B);return;}
    unsigned b=(1<<pivots[i])-1;for(auto u:pivots)b&=~(1<<u);
    for(unsigned a=b;;a=(a-1)&b){B.push_back(a|(1<<pivots[i]));add(add,i+1);B.pop_back();if(!a)break;}
   };f(f,0);return;
  }
  for(unsigned i=next;i+d<=n;i++){pivots.push_back(i);self(self,d-1,i+1);pivots.pop_back();}
 };
 for(unsigned d=1;d<=n;d++)generate(generate,d,0);
 std::vector<unsigned> A;
 auto invert=[&](auto&self,Span P)->void{
  if(A.size()==n){GL[n].push_back(A);return;}
  for(unsigned l=1;l<(1u<<n);l++){Span Q=P;if(!Q.add(l))continue;A.push_back(l);self(self,Q);A.pop_back();}
 };if(n<=3)invert(invert,Span{});
}
W key(const Triple& X){return W(X[0])|(W(X[1])<<16)|(W(X[2])<<32);}
W canon(Triple X){
 const W z=key(X);if(auto p=memo.find(z);p!=memo.end())return p->second;
 std::vector<unsigned> R,C;Span L,P;
 for(unsigned i=0;i<4;i++){unsigned x=0;for(unsigned j=0;j<3;j++)x|=((X[j]>>(4*i))&15)<<(4*j);if(L.add(x))R.push_back(i);}
 for(unsigned c=0;c<4;c++){unsigned x=0;for(unsigned i=0;i<R.size();i++)for(unsigned j=0;j<3;j++)if(X[j]>>(4*R[i]+c)&1)x|=1<<(4*j+i);if(P.add(x))C.push_back(c);}
 bool transp=R.size()>C.size();if(transp)std::swap(R,C);
 unsigned r=R.size(), t=C.size();
 if(!r)return 0;
 if(r>3)return ~W(0);
 std::vector<std::array<unsigned,3>> v;
 for(unsigned j=0;j<t;j++){
  std::array<unsigned,3>a{};for(unsigned i=0;i<r;i++)for(unsigned e=0;e<3;e++){const unsigned k=transp?4*C[j]+R[i]:4*R[i]+C[j];if(X[e]>>k&1)a[e]|=1<<i;}
  v.push_back(a);
 }
 W best=~W(0);
 for(const auto&A:GL[r]){
  Span Q;
  for(auto a:v){unsigned x=0;for(unsigned j=0;j<3;j++)x|=linear(A,a[j])<<(r*j);Q.add(x);}
  assert(Q.r==t);
  W e=(transp?1:0)|(r<<1)|(t<<4);unsigned out=7;
  for(unsigned i=0;i<3*r;i++)if(Q.P[i]){for(unsigned j=i+1;j<3*r;j++)if(Q.P[j]>>i&1)Q.P[j]^=Q.P[i];}
  for(unsigned i=0;i<3*r;i++)if(Q.P[i]){e|=W(Q.P[i])<<out;out+=3*r;}
  best=std::min(best,e);
 }
 memo[z]=best;return best;
}
unsigned rank(U x){Span S;for(unsigned r=0;r<4;r++)S.add((x>>(4*r))&15);return S.r;}
inline void load(const std::array<std::string,3>&files){
 for(unsigned i=1;i<=4;i++)makeSpaces(i);
 std::unordered_set<W> all[3];unsigned total=0;
 for(unsigned m=1;m<=3;m++){
  std::ifstream I(files[m-1]);std::string line,tag;
  while(std::getline(I,line)){
   std::istringstream V(line);V>>tag;if(tag!="tensor")continue;
   unsigned s,t;V>>s>>t;std::array<unsigned,7>M;for(auto& u:M)V>>u;++total;
   for(unsigned q=0;q<3;q++)for(auto& J:spaces[t]){
    Triple X;
    for(unsigned e=0;e<3;e++){U z=0;for(unsigned i=0;i<s;i++)for(unsigned j=0;j<J.size();j++)z|=parity(((M[Lines[q][e]]>>(i*t))&((1u<<t)-1))&J[j])<<(4*i+j);X[e]=z;}
    std::array<unsigned,3>R={rank(X[0]),rank(X[1]),rank(X[2])};std::sort(R.begin(),R.end());if(R[1]<1||R[2]<2)continue;
    projected[q].insert(canon(X));
   }
  }
 }
 std::cerr<<"projected profiles "<<total<<" canonical";for(auto&S:projected)std::cerr<<' '<<S.size();std::cerr<<'\n';
 for(auto &S:projected)assert(S.size()==149);
}
inline bool covered(unsigned line,Triple T){
 std::array<unsigned,3> R={rank(T[0]),rank(T[1]),rank(T[2])};std::sort(R.begin(),R.end());
 if(R[1]<1||R[2]<2)return false;
 return projected[line].count(canon(T));
}
}
