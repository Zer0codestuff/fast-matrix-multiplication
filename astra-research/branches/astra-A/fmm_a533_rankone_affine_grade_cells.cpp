#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
using R=std::array<U,8>;
int high(R const&a){for(int j=7;j>=0;j--)if(a[j])return 64*j+63-__builtin_clzll(a[j]);return -1;}
void xors(R &a,R const&b){for(int j=0;j<8;j++)a[j]^=b[j];}
int main(){
 int a,b,N;std::cin>>a>>b>>N;assert(a<=20&&b<=27&&a*b<=512);
 std::vector<std::vector<R>>Q(a,std::vector<R>(b));
 for(auto&v:Q)for(auto&r:v)for(auto&c:r)std::cin>>c;
 int ng;std::cin>>ng;std::vector<R>G(ng);for(auto&z:G)for(auto&x:z)std::cin>>x;
 std::array<R,512>B{};std::array<uint32_t,512>C{},stamp{};
 std::vector<R>Z(b);uint32_t prev=0,count=0,spaces=0,maxk=0;
 for(uint32_t t=1;t<(1u<<a);t++){
  uint32_t u=t^(t>>1),d=__builtin_ctz(u^prev);prev=u;for(int j=0;j<b;j++)xors(Z[j],Q[d][j]);std::vector<uint32_t>K;
  for(int j=0;j<b;j++){
   R x=Z[j];uint32_t z=1u<<j;
   int k=high(x);
   while(k>=0){if(stamp[k]!=t){stamp[k]=t;B[k]=x;C[k]=z;break;}xors(x,B[k]);z^=C[k];k=high(x);}
   if(k<0)K.push_back(z);
  }
  if(K.size()>maxk)maxk=K.size();assert(K.size()<20);
  std::vector<uint32_t>R0{0};for(auto s:K){auto n=R0.size();for(unsigned j=0;j<n;j++)R0.push_back(s^R0[j]);}
  for(int j=0;j<ng;j++){
   R y=G[j];uint32_t w=0;int k=high(y);while(k>=0&&stamp[k]==t){xors(y,B[k]);w^=C[k];k=high(y);}
   if(k>=0)continue;spaces++;for(auto x:R0)if(x^w){std::cout<<j<<" "<<u<<" "<<(x^w)<<"\n";count++;}
  }
 }
 std::cout<<"DONE "<<((1u<<a)-1)<<" "<<spaces<<" "<<count<<" "<<maxk<<"\n";
}
