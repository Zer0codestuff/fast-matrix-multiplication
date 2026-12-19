#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <map>
using U=uint32_t;
using Base=std::array<U,4>;
struct Flag {std::array<int,4>P{};std::vector<std::pair<int,int>> free;U offset=0,len=0;};
std::array<Flag,512> F;
std::vector<U> marks;
std::vector<U> Sm;
U transpose(U x){U y=0;for(unsigned i=0;i<3;i++)for(unsigned j=0;j<3;j++)y|=(x>>(3*i+j)&1)<<(3*j+i);return y;}
unsigned rank(std::array<U,4> R){
 unsigned n=0;U P[3]={};for(U x:R)for(int j=2;j>=0;j--)if(x>>j&1){if(P[j])x^=P[j];else{P[j]=x;n++;break;}}
 return n;
}
U index(Base A){
 std::array<U,9>P{};U mask=0;
 for(U x:A)while(x){int j=31-__builtin_clz(x);if(P[j])x^=P[j];else{P[j]=x;mask|=1u<<j;break;}}
 assert(__builtin_popcount(mask)==4);
 for(U p=mask;p;p&=p-1){int j=__builtin_ctz(p);for(U q=p&(p-1);q;q&=q-1){int k=__builtin_ctz(q);if(P[k]>>j&1)P[k]^=P[j];}}
 const auto&G=F[mask];U c=0;
 for(unsigned i=0;i<G.free.size();i++){auto [j,k]=G.free[i];c|=(P[j]>>k&1)<<i;}
 assert(c<G.len);return G.offset+c;
}
U ev(U a,U v){U x=0;for(unsigned i=0;i<3;i++)x|=(__builtin_popcount((a>>(3*i))&v)&1)<<i;return x;}
unsigned maxev(Base A){
 unsigned m=0;for(U x=1;x<8;x++){Base Z;for(unsigned i=0;i<4;i++)Z[i]=ev(A[i],x);m=std::max(m,rank(Z));}return m;
}
int main(){
 U total=0;
 for(U m=0;m<512;m++)if(__builtin_popcount(m)==4){
  auto&c=F[m];unsigned j=0;
  for(unsigned p=0;p<9;p++)if(m>>p&1){c.P[j++]=p;for(unsigned q=0;q<p;q++)if(!(m>>q&1))c.free.emplace_back(p,q);}
  c.offset=total;c.len=1u<<c.free.size();total+=c.len;
 }
 marks.resize(total,0);
 U n=0,processed=0;
 for(U m=0;m<512;m++)if(F[m].len){
  auto &g=F[m];
  for(U c=0;c<g.len;c++){
   U pos=g.offset+c;if(marks[pos])continue;
   Base A;for(unsigned i=0;i<4;i++)A[i]=1u<<g.P[i];
   std::array<U,9>V0{};for(unsigned i=0;i<g.free.size();i++)if(c>>i&1){auto [j,k]=g.free[i];V0[j]|=1u<<k;}
   for(unsigned i=0;i<4;i++)A[i]|=V0[g.P[i]];
   assert(index(A)==pos);std::vector<Base>Q={A};marks[pos]=++n;
   for(unsigned z=0;z<Q.size();z++){
    Base R=Q[z],B=R;
    auto add=[&](Base X){U i=index(X);if(!marks[i]){marks[i]=n;Q.push_back(X);}else assert(marks[i]==n);};
    for(auto &x:B)x=transpose(x);add(B);
    for(unsigned a=0;a<3;a++)for(unsigned b=0;b<3;b++)if(a!=b){
     B=R;for(auto &u:B)u^=((u>>(3*a))&7)<<(3*b);add(B);
     B=R;for(auto &u:B)for(unsigned j=0;j<3;j++)if(u>>(3*j+a)&1)u^=1u<<(3*j+b);add(B);
    }
   }
   unsigned l=maxev(A);Base B=A;for(auto&x:B)x=transpose(x);unsigned r=maxev(B);
   std::array<unsigned,4> er{},dr{};
   for(U x=1;x<512;x++){
    std::array<U,4> r0={x&7,(x>>3)&7,(x>>6)&7,0};U k=rank(r0);
    bool d=true;for(U y:A)d&=!(__builtin_popcount(x&y)&1);
    if(d)dr[k]++;
   }
   for(U x=1;x<16;x++){U y=0;for(unsigned j=0;j<4;j++)if(x>>j&1)y^=A[j];er[rank({y&7,(y>>3)&7,(y>>6)&7,0})]++;}
   processed+=Q.size();
   std::cout<<"ORBIT "<<n;for(U z:A)std::cout<<" "<<z;std::cout<<" "<<Q.size()<<" "<<l<<" "<<r;
   for(unsigned k=1;k<4;k++)std::cout<<" "<<er[k];
   for(unsigned k=1;k<4;k++)std::cout<<" "<<dr[k];
   std::cout<<"\n";
  }
 }
 assert(processed==total);
 std::cout<<"DONE "<<total<<" "<<processed<<" "<<n<<"\n";
}
