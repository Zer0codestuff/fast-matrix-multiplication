#include <array>
#include <cassert>

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
int main(){
 int R[3][3][3];for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)std::cin>>R[i][j][k];
 const U FULL=(U(1)<<48)-1;std::array<std::vector<std::array<U,3>>,3> X;
 for(int i=0;i<3;i++){
  int n;std::cin>>n;assert(n>0);
  for(int j=0;j<n;j++){U a,b;std::cin>>a>>b;assert(!(b&~a));X[i].push_back({FULL^a,a^b,b});}
 }
 int best=48*R[0][0][0];std::array<int,3>K={-1,-1,-1};
 for(int i=0;i<int(X[0].size());i++)for(int j=0;j<int(X[1].size());j++){
  std::array<std::array<U,3>,3> m;for(int a=0;a<3;a++)for(int b=0;b<3;b++)m[a][b]=X[0][i][a]&X[1][j][b];
  for(int k=0;k<int(X[2].size());k++){
   int s=0;const auto& c=X[2][k];
   for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(m[a][b])for(int x=0;x<3;x++)s+=__builtin_popcountll(m[a][b]&c[x])*R[a][b][x];
   if(s<best){best=s;K={i,j,k};}
  }
 }
 std::cout<<"{\"upper\":"<<best<<",\"arg\":["<<K[0]<<","<<K[1]<<","<<K[2]<<"]}\n";
}
