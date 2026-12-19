#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;using Z=uint64_t;
struct Flag{Z v,ku,kw;U seed,subset;};
Z code(std::array<U,6>A){
 for(U i=0,k=0;i<9&&k<6;i++){
  U j=k;while(j<6&&!(A[j]>>i&1))j++;
  if(j==6)continue;std::swap(A[j],A[k]);for(U p=0;p<6;p++)if(p!=k&&(A[p]>>i&1))A[p]^=A[k];++k;
 }
 Z z=0;for(U i=0;i<6;i++)z|=Z(A[i])<<(9*i);return z;
}
int main(){
 U n;std::cin>>n;
 std::map<Z,std::map<std::array<Z,3>,Flag>> D;Z eligible=0;
 for(U s=0;s<n;s++){
  std::array<U,15>A{},B{},C{};for(U j=0;j<15;j++)std::cin>>A[j]>>B[j]>>C[j];
  std::array<U,1<<15>u{},w{};for(U x=1;x<(1u<<15);x++){U b=__builtin_ctz(x),y=x&(x-1);u[x]=u[y]^A[b];w[x]=w[y]^C[b];}
  for(U m=63;m<(1u<<15);){
   bool a0=false,b0=false;
   for(U q=m;q&&(!a0||!b0);q=(q-1)&m){a0|=!u[q];b0|=!w[q];}
   if(a0&&b0){
    ++eligible;std::array<U,6>I{},V{};U k=0;
    for(U q=m;q;q&=q-1)I[k++]=__builtin_ctz(q);
    std::sort(I.begin(),I.end(),[&](U i,U j){return B[i]<B[j];});assert(k==6);
    Z z=0;
    for(U k=0;k<6;k++){V[k]=B[I[k]];z|=Z(V[k])<<(9*k);}
    auto p=code(V);auto&V0=D[p];Z ku=1,kw=1;std::array<U,64>R{};
    for(U q=1;q<64;q++){U f=R[q&(q-1)]|(1u<<I[__builtin_ctz(q)]);R[q]=f;if(!u[f])ku|=1ull<<q;if(!w[f])kw|=1ull<<q;}
    V0.emplace(std::array<Z,3>{z,ku,kw},Flag{z,ku,kw,s,m});
   }
   U low=m&-m,r=m+low;m=(((r^m)>>2)/low)|r;
  }
 }
 std::map<U,U>H;std::vector<std::pair<U,Z>>A;
 for(auto &[g,a]:D){H[a.size()]++;if(a.size()>=4)A.emplace_back(a.size(),g);}
 std::sort(A.begin(),A.end(),std::greater<>());
 for(U j=0;j<std::min<size_t>(A.size(),128);j++){
  auto [n,g]=A[j];auto &L=D[g];std::cout<<"GROUP "<<g<<" "<<n<<"\n";
  U q=0;for(auto &[h,f]:L){if(q++>=48)break;std::cout<<"FLAG "<<f.seed<<" "<<f.subset<<" "<<f.v<<" "<<f.ku<<" "<<f.kw<<"\n";}
 }
 for(auto [k,v]:H)std::cout<<"HIST "<<k<<" "<<v<<"\n";
 std::cout<<"DONE "<<n<<" "<<eligible<<" "<<D.size()<<" "<<A.size()<<"\n";
}
