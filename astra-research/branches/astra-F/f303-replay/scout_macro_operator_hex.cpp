#include <array>
#include <algorithm>
#include <iostream>
#include <cmath>
#include <iomanip>
constexpr int R=7,D=8,N=16;
using A=std::array<std::array<std::array<int,4>,3>,7>;
A a={{{{{1,0,0,1},{1,0,0,1},{1,0,0,1}}},
       {{{0,0,1,1},{1,0,0,0},{0,1,0,-1}}},
       {{{1,0,0,0},{0,1,0,-1},{0,0,1,1}}},
       {{{0,0,0,1},{-1,0,1,0},{1,1,0,0}}},
       {{{1,1,0,0},{0,0,0,1},{-1,0,1,0}}},
       {{{-1,0,1,0},{1,1,0,0},{0,0,0,1}}},
       {{{0,1,0,-1},{0,0,1,1},{1,0,0,0}}}}};
int inn[8][4][4][4], contrib[7][8][16][16][16];
double spec(const int (&b)[16][16],int nt){
 double v[N],z[N],y[N],last=0;
 for(int i=0;i<N;i++)v[i]=1;
 for(int k=0;k<nt;k++){
  for(int i=0;i<N;i++){y[i]=0;for(int j=0;j<N;j++)y[i]+=b[i][j]*v[j];}
  double nrm=0;
  for(int j=0;j<N;j++){z[j]=0;for(int i=0;i<N;i++)z[j]+=b[i][j]*y[i];nrm=std::max(nrm,z[j]);}
  if(nrm==0)return 0;
  for(int j=0;j<N;j++)v[j]=z[j]/nrm;
  last=nrm;
 }
 return std::sqrt(last);
}
int main(){
 for(int g=0;g<8;g++)for(int x=0;x<4;x++)for(int i=0;i<4;i++)for(int j=0;j<4;j++){
  int p=g/4,q=(g/2)%2,s=g%2;
  for(int t=0;t<7;t++)inn[g][x][i][j]+=std::abs(a[t][0][i^(2*p+s)]*a[t][1][j^(2*s+q)]*a[t][2][x^(2*q+p)]);
 }
 for(int t=0;t<7;t++)for(int g=0;g<D;g++)for(int w=0;w<16;w++)for(int i=0;i<16;i++)for(int j=0;j<16;j++){
  contrib[t][g][w][i][j]=std::abs(a[t][2][w/4]*a[t][0][i/4]*a[t][1][j/4])*inn[g][w%4][i%4][j%4];
 }
 double best=1e9,b2=1e9;int bg=0;std::array<int,16> order={0,1,2,3,12,13,14,15,4,5,6,7,8,9,10,11};
 for(int g=0;g<(1<<21);g+=8){
  double maxz=0;
  for(int w:order){
   int b[N][N]{};
   for(int t=0;t<7;t++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)b[i][j]+=contrib[t][(g>>(3*t))&7][w][i][j];
   double v=spec(b,22);maxz=std::max(v,maxz);
   if(maxz>=best)break;
  }
  if(maxz<best){best=maxz;bg=g; std::cout<<std::setprecision(16)<<"best "<<best<<" levelroot "<<sqrt(best)<<" g ";for(int t=0;t<7;t++)std::cout<<((bg>>(3*t))&7)<<' ';std::cout<<'\n';}
 }
 for(int w=0;w<16;w++){
  int b[N][N]{};
  for(int t=0;t<7;t++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)b[i][j]+=contrib[t][(bg>>(3*t))&7][w][i][j];
  std::cout<<"norm "<< w <<' '<<spec(b,100)<<'\n';
 }
}
