#include <array>
#include <cstdint>
#include <iostream>
using U=uint64_t;
struct W{std::array<U,4>a{};};
int top(const W& x){for(int k=3;k>=0;k--)if(x.a[k])return 64*k+63-__builtin_clzll(x.a[k]);return -1;}
void add(W& x,const W& y){for(int k=0;k<4;k++)x.a[k]^=y.a[k];}
W outer(unsigned a,unsigned b){W x;for(int j=0;j<16;j++)if(a>>j&1)x.a[j/4]|=U(b)<<(16*(j%4));return x;}
unsigned rank(std::array<W,48>&v){
 W P[256];bool seen[256]{};unsigned r=0;
 for(auto x:v)while(true){int p=top(x);if(p<0)break;if(!seen[p]){P[p]=x;seen[p]=true;++r;break;}add(x,P[p]);}
 return r;
}
int main(){
 std::array<unsigned,48>A{},B{},C{};std::array<bool,65536>center{};
 for(auto& x:A)std::cin>>x;for(auto& x:B)std::cin>>x;for(auto& x:C){std::cin>>x;center[x]=true;}
 std::array<W,48> F{},G{};std::array<std::array<W,48>,16> E{},H{};
 for(int i=0;i<48;i++){
  F[i]=outer(A[i],C[i]);G[i]=outer(B[i],C[i]);
  for(int j=0;j<16;j++){E[j][i]=outer(A[i],1u<<j);H[j][i]=outer(B[i],1u<<j);}
 }
 std::array<std::array<unsigned,49>,49>out{};
 for(unsigned i=1;i<65536;i++){
  int k=__builtin_ctz(i);unsigned x=i^(i>>1);
  for(unsigned j=0;j<48;j++){add(F[j],E[k][j]);add(G[j],H[k][j]);}
  if(!center[x])++out[rank(F)][rank(G)];
 }
 for(unsigned i=0;i<=48;i++)for(unsigned j=0;j<=48;j++)if(out[i][j])std::cout<<i<<" "<<j<<" "<<out[i][j]<<"\n";
}
