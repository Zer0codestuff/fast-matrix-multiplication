#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
using U=uint64_t;
std::array<std::array<unsigned,3>,49>D{};
std::array<std::array<unsigned,16>,3> pivot{};
unsigned rank0[3],k,lim,n;
U avoid=0,cnt[17][17][17]{},choose[50][17]{};
bool print_mask;
void go(unsigned j,unsigned lo,U mask){
 if(j==k){
  ++cnt[rank0[0]][rank0[1]][rank0[2]];
  if(print_mask)std::cout << mask << " "<<rank0[0]<<" "<<rank0[1]<<" "<<rank0[2]<<"\n";
  return;
 }
 for(unsigned i=lo;i+k-j<=n;i++){
  int p[3];
  for(unsigned m=0;m<3;m++){
   unsigned x=D[i][m];p[m]=-1;
   while(x){
    int q=31-__builtin_clz(x);if(!pivot[m][q]){p[m]=q;pivot[m][q]=x;++rank0[m];break;}x^=pivot[m][q];
   }
  }
  if(rank0[0]<=lim && rank0[1]<=lim && rank0[2]<=lim)go(j+1,i+1,mask|(U(1)<<i));
  else avoid+=choose[n-i-1][k-j-1];
  for(unsigned m=0;m<3;m++)if(p[m]>=0){pivot[m][p[m]]=0;--rank0[m];}
 }
}
int main(int argc,char**argv){
 if(argc<3)return 1;k=std::stoul(argv[1]);lim=std::stoul(argv[2]);print_mask=argc>=4;
 std::cin>>n;if(n!=49||k>16||lim>16)return 2;
 for(unsigned i=0;i<n;i++)for(unsigned m=0;m<3;m++)std::cin>>D[i][m];
 for(unsigned i=0;i<=n;i++){choose[i][0]=1;for(unsigned j=1;j<=k;j++)if(j<=i)choose[i][j]=(i?choose[i-1][j-1]+choose[i-1][j]:0);}
 go(0,0,0);
 U sum=avoid;
 for(unsigned i=0;i<=lim;i++)for(unsigned j=0;j<=lim;j++)for(unsigned l=0;l<=lim;l++)if(cnt[i][j][l]){
  std::cerr<<i<<" "<<j<<" "<<l<<" "<<cnt[i][j][l]<<"\n";sum+=cnt[i][j][l];
 }
 if(sum!=choose[n][k])return 3;
 std::cerr<<"pruned "<<avoid<<" still deep "<<sum-avoid<<" total "<<sum<<"\n";
}
