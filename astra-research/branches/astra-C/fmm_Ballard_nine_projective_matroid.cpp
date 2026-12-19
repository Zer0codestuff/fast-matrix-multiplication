#include <algorithm>
#include <array>
#include <iostream>
using namespace std;
constexpr int N=23,D=9,p=65521;
int seedv[N][D],invv[p],rotv[N],fv[3][N][D],used[9],T[9][9],B[9][9],R[512];
int md(long long x){auto z=x%p;return z<0?z+p:z;}
void dfs(int i,int r,int mask){
 R[mask]=r;
 for(int k=i;k<9;k++){
  int v[D],j0=-1;for(int z=0;z<D;z++)v[z]=T[k][z];
  for(int j=0;j<D;j++){
   if(!v[j])continue;
   if(!B[j][j]){j0=j;int h=invv[v[j]];for(int t=j;t<D;t++)B[j][t]=md((long long)v[t]*h);break;}
   int h=v[j];for(int t=j;t<D;t++)v[t]=md(v[t]-(long long)h*B[j][t]);
  }
  dfs(k+1,r+(j0>=0),mask|(1<<k));
  if(j0>=0)for(int t=0;t<D;t++)B[j0][t]=0;
 }
}
int main(){
 invv[1]=1;for(int i=2;i<p;i++)invv[i]=p-(long long)(p/i)*invv[p%i]%p;
 for(int i=0;i<N;i++){cin>>rotv[i];for(int j=0;j<D;j++){cin>>seedv[i][j];seedv[i][j]=md(seedv[i][j]);}}
 for(int i=0;i<N;i++)for(int j=0;j<D;j++){fv[0][i][j]=seedv[i][j];fv[1][i][j]=seedv[rotv[rotv[i]]][j];fv[2][i][j]=seedv[rotv[i]][j];}
 int n;cin>>n;
 while(n--){
  for(int j=0;j<9;j++){cin>>used[j];cout<<used[j]<<" ";}cout<<"|";
  for(int m=0;m<3;m++){
   for(int j=0;j<9;j++)for(int z=0;z<D;z++)T[j][z]=fv[m][used[j]][z];
   dfs(0,0,0);
   for(int s=1;s<512;s++){
    if(R[s]==__builtin_popcount(s))continue;
    bool circ=true;for(int t=0;t<9;t++)if((s>>t&1)&&R[s^(1<<t)]!=__builtin_popcount(s)-1)circ=false;
    if(circ)cout<<" "<<s;
   }
   cout<<"|";
  }
  cout<<"\n";
 }
}
