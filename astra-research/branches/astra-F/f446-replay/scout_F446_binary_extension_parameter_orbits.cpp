#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
constexpr int m[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
int rk(array<uint16_t,8>R){
 int r=0;
 for(int k=0;k<8;k++){
  int j=r;
  while(j<8&&((R[j]>>(2*k))&3)==0)j++;
  if(j==8)continue;
  swap(R[j],R[r]);
  int v=(R[r]>>(2*k))&3,h=m[v][v];
  uint16_t u[4]={0,0,0,0};
  for(int z=1;z<4;z++){
   const int f=m[z][h];
   for(int a=k;a<8;a++)u[z]|=m[f][(R[r]>>(2*a))&3]<<(2*a);
  }
  for(j=r+1;j<8;j++)R[j]^=u[(R[j]>>(2*k))&3];
  r++;
 }
 return r;
}
int main(){
 int N;cin>>N;
 for(int q=0;q<N;q++){
  int d[3];for(int&x:d)cin>>x;assert(d[0]==8&&d[1]==8&&d[2]==8);
  int A[8][8][8];for(auto&B:A)for(auto&C:B)for(auto&x:C){cin>>x;assert(x>=0&&x<4);}
  cout<<q;
  for(int a=0;a<3;a++){
   array<uint16_t,8> S[4][8]{};
   for(int i=0;i<8;i++)for(int j=0;j<8;j++)for(int k=0;k<8;k++){
    const int z[3]={i,j,k};
    for(int u=1;u<4;u++)S[u][z[a]][z[(a+1)%3]]|=m[u][A[i][j][k]]<<(2*z[(a+2)%3]);
   }
   long long h[9]={};
   for(int k=1;k<65536;k++){
    int i=0;while(((k>>(2*i))&3)==0)i++;
    if(((k>>(2*i))&3)!=1)continue;
    array<uint16_t,8> R{};
    for(int j=i;j<8;j++){
     int u=(k>>(2*j))&3;
     if(u){auto&V=S[u][j];for(int r=0;r<8;r++)R[r]^=V[r];}
    }
    h[rk(R)]++;
   }
   cout<<" :";for(auto x:h)cout<<" "<<x;
  }
  cout<<endl;
 }
}
