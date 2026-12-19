#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using U=uint32_t;using U64=uint64_t;
struct Record{std::array<U,4>E;U n;};
U transpose(U x){U t=0;for(U i=0;i<3;i++)for(U j=0;j<3;j++)t|=((x>>(3*i+j))&1)<<(3*j+i);return t;}
U64 code(std::array<U,4> A){
 for(U i=0,k=0;i<9&&k<4;i++){
  U j=k;while(j<4&&!(A[j]>>i&1))j++;
  if(j==4)continue;std::swap(A[j],A[k]);for(U p=0;p<4;p++)if(p!=k&&(A[p]>>i&1))A[p]^=A[k];++k;
 }
 return U64(A[0])|(U64(A[1])<<9)|(U64(A[2])<<18)|(U64(A[3])<<27);
}
int main(int argc,char**argv){
 assert(argc==2);std::ifstream in(argv[1]);std::string t;std::vector<Record>R;unsigned n;
 while(in>>t&&t=="ORBIT"){
  Record r;in>>n>>r.E[0]>>r.E[1]>>r.E[2]>>r.E[3]>>r.n;assert(n==R.size()+1);R.push_back(r);for(U j=0,q;j<8;j++)in>>q;
 }
 assert(R.size()==162);std::unordered_set<U64>C;
 for(auto&r:R)assert(C.insert(code(r.E)).second);
 std::vector<std::array<U,512>> L,M;
 for(U a=1;a<8;a++)for(U b=1;b<8;b++)for(U c=1;c<8;c++)if(a!=b&&a!=c&&b!=c&&(a^b^c)){
  auto transf=[&](U x){
   std::array<U,3>P={a,b,c};U y=0;
   for(U j=0;j<3;j++)for(U k=0;k<3;k++)if(P[j]>>k&1)y^=((x>>(3*k))&7)<<(3*j);
   return y;
  };
  std::array<U,512>P{},Q{};for(U x=0;x<512;x++){P[x]=transf(x);Q[x]=transpose(transf(transpose(x)));}L.push_back(P);M.push_back(Q);
 }
 assert(L.size()==168);
 U64 total=0;
 for(unsigned i=0;i<R.size();i++){
  Record r=R[i];std::unordered_set<U64> S;S.reserve(r.n);
  for(unsigned trans=0;trans<2;trans++){
   auto E=r.E;if(trans)for(auto& x:E)x=transpose(x);
   for(auto&A:L){
    auto X=E;for(auto&x:X)x=A[x];
    for(auto&B:M){auto Y=X;for(auto&y:Y)y=B[y];S.insert(code(Y));}
   }
  }
  assert(S.size()==r.n);unsigned k=0;for(U64 x:C)k+=S.count(x);assert(k==1);
  total+=S.size();
 }
 const U64 grassmann=(511ull*255*127*63)/(15ull*7*3);
 assert(total==grassmann);
 std::cout<<"certified "<<R.size()<<" disjoint orbits, total "<<total<<" = Gaussian(9,4,2)\n";
}
