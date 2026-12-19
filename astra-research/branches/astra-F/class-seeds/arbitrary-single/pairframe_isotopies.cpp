#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <set>
#include <algorithm>
using M=uint16_t;
M mul(M A,M B){
 M z=0;for(int i=0;i<4;i++){unsigned x=(A>>(i*4))&15,y=0;for(int j=0;j<4;j++)if(x>>j&1)y^=(B>>(j*4))&15;z|=y<<(4*i);}return z;
}
int main(){
 std::array<M,65536> inv{};std::array<uint8_t,65536> rk{};std::vector<M> G;
 for(unsigned A=0;A<65536;A++){
  unsigned R[4];for(int i=0;i<4;i++)R[i]=((A>>(4*i))&15)|(1u<<(4+i));
  unsigned r=0;
  for(unsigned j=0;j<4;j++){
   unsigned q=r;while(q<4&&!(R[q]>>j&1))q++;
   if(q==4)continue;
   std::swap(R[q],R[r]);
   for(unsigned k=0;k<4;k++)if(k!=r&&(R[k]>>j&1))R[k]^=R[r];
   r++;
  }
  rk[A]=r;
  if(r==4){unsigned v=0;for(int i=0;i<4;i++)v|=(R[i]>>4)<<(4*i);inv[A]=v;G.push_back(A);}
 }
 if(G.size()!=20160)return 2;
 std::array<std::array<M,48>,3>A{},B{};
 for(auto& P:A)for(auto& x:P){unsigned z;std::cin>>z;x=z;}
 for(auto& P:B)for(auto& x:P){unsigned z;std::cin>>z;x=z;}
 std::array<int,65536> lookup;lookup.fill(-1);
 for(int i=0;i<48;i++){if(lookup[B[0][i]]>=0)return 3;lookup[B[0][i]]=i;}
 int i0=-1,j0=-1,k0=-1,l0=-1,best=48*48;
 for(int i=0;i<48;i++)for(int j=i+1;j<48;j++){
  if(inv[A[1][i]^A[1][j]]){k0=i;l0=j;}
  if(!inv[A[0][i]^A[0][j]])continue;
  int b=0;
  for(int x=0;x<48;x++)for(int y=0;y<48;y++)
   if(inv[B[0][x]^B[0][y]]&&rk[A[0][i]]==rk[B[0][x]]&&rk[A[0][j]]==rk[B[0][y]]&&rk[A[1][i]]==rk[B[1][x]]&&rk[A[1][j]]==rk[B[1][y]]&&rk[A[1][i]^A[1][j]]==rk[B[1][x]^B[1][y]])b++;
  if(b<best){best=b;i0=i;j0=j;}
 }
 if(i0<0||k0<0)return 4;
 M S=inv[A[0][i0]^A[0][j0]],T=A[1][k0]^A[1][l0];unsigned tries=0,good=0;
 std::set<std::array<int,48>> seen;
 for(int x=0;x<48;x++)for(int y=0;y<48;y++){
  M U=B[0][x]^B[0][y];
  if(!inv[U]||rk[A[0][i0]]!=rk[B[0][x]]||rk[A[0][j0]]!=rk[B[0][y]]||rk[A[1][i0]]!=rk[B[1][x]]||rk[A[1][j0]]!=rk[B[1][y]]||rk[A[1][i0]^A[1][j0]]!=rk[B[1][x]^B[1][y]])continue;
  for(M Q:G){
   ++tries;
   M P=mul(mul(U,Q),S);
   if(mul(mul(P,A[0][i0]),inv[Q])!=B[0][x])continue;
   std::array<int,48> p;bool ok=true;
   for(int i=0;i<48;i++){
    int j=lookup[mul(mul(P,A[0][i]),inv[Q])];
    if(j<0||rk[A[1][i]]!=rk[B[1][j]]){ok=false;break;}p[i]=j;
   }
   if(!ok)continue;
   M V=B[1][p[k0]]^B[1][p[l0]];
   if(!inv[V])continue;
   M R=mul(mul(inv[V],Q),T);
   for(int i=0;i<48;i++)if(mul(mul(Q,A[1][i]),inv[R])!=B[1][p[i]]){ok=false;break;}
   if(!ok)continue;
   ++good;
   if(!seen.insert(p).second)continue;
   M d=mul(mul(R,A[2][47]),inv[P])^B[2][p[47]];
   for(int i=0;i<48;i++)if((mul(mul(R,A[2][i]),inv[P])^B[2][p[i]])!=d)return 5;
   std::cout<<"map "<<P<<" "<<Q<<" "<<R<<" "<<d;
   for(auto z:p)std::cout<<" "<<z;
   std::cout<<"\n";
  }
 }
 std::cout<<"result "<<tries<<" transformations "<<good<<" unique_maps "<<seen.size()<<"\n";
}
