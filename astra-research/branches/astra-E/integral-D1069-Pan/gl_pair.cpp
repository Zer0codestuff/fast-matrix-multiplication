#include <iostream>
#include <algorithm>
#include <vector>
#include <array>
#include <unordered_map>
#include <climits>
#include <cstdint>
using namespace std;
using Tri=array<int,3>;
using Profil=array<int,7>;
int cst[49][49][49]; vector<Tri> ok;
unordered_map<uint64_t,int> mem;
int ker(Tri x,Tri y){
 uint64_t k=0;
 for(int z:x)k=(k<<6)|z;
 for(int z:y)k=(k<<6)|z;
 auto where=mem.find(k); if(where!=mem.end())return where->second;
 int best=INT_MAX;
 auto p=[&](Tri a,Tri b){
   b={b[2],b[0],b[1]};int u[3][3],v[3];
   for(int z=0;z<3;++z)v[z]=min(a[z],b[z]);
   for(int m=0;m<8;++m){
      int t[3];
      for(int z=0;z<3;++z){t[z]=(m>>z&1)?v[z]:0;u[z][0]=a[z]-t[z];u[z][1]=b[z]-t[z];u[z][2]=t[z];}
      int price=t[0]*t[1]+t[1]*t[2]+t[0]*t[2];
      for(auto z:ok)price+=u[0][z[0]]*u[1][z[1]]*u[2][z[2]];
      best=min(best,price);
   }
 };
 p(x,y);p(y,x);
 mem[k]=best;return best;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);mem.reserve(1000000);
 for(int i=1;i<=48;++i)for(int j=1;j<=48;++j)for(int k=1;k<=48;++k)cin>>cst[i][j][k];
 int okx[]={1,0,1},oky[]={0,1,1};
 for(int i=0;i<3;++i)for(int j=0;j<3;++j)for(int k=0;k<3;++k)
 if(((okx[i]&&okx[j])||(oky[j]&&oky[k]))&&((okx[j]&&okx[k])||(oky[k]&&oky[i]))&&((okx[k]&&okx[i])||(oky[i]&&oky[j])))ok.push_back({i,j,k});
 int n,base;cin>>n>>base;
 int g=-1,u=-1,v=-1,w=-1;uint64_t tests=0;
 for(int l=0;l<n;++l){
   array<vector<Profil>,3> A;
   for(auto& L:A){
      int d;cin>>d;L.resize(d);
      for(auto &X:L)for(int &z:X)cin>>z;
   }
   for(int i=0;i<(int)A[0].size();++i)
   for(int j=0;j<(int)A[1].size();++j)
   for(int k=0;k<(int)A[2].size();++k){
     ++tests;
     array<Tri,7> shape;
     array<int,7> R;int c=0;
     for(int s=0;s<7;++s){shape[s]={A[0][i][s],A[1][j][s],A[2][k][s]};auto x=shape[s];R[s]=cst[x[0]][x[1]][x[2]];c+=R[s];}
     int E[7][7]={};bool zero=true;
     for(int s=0;s<7;++s)for(int t=s+1;t<7;++t){
       E[s][t]=max(0,R[s]+R[t]-ker(shape[s],shape[t]));if(E[s][t])zero=false;
     }
     if(!zero){
       int dp[128];fill(dp,dp+128,-1);dp[0]=0;
       auto solve=[&](auto &self,int m)->int{
         if(dp[m]>=0)return dp[m];int s=__builtin_ctz(m);m^=1<<s;
         int b=self(self,m);
         for(int t=s+1;t<7;++t)if((m>>t&1)&&E[s][t])b=max(b,E[s][t]+self(self,m^(1<<t)));
         return dp[m^(1<<s)]=b;
       };
       c-=solve(solve,127);
     }
     if(c<base){base=c;g=l;u=i;v=j;w=k;}
   }
 }
 cout<<base<<" "<<g<<" "<<u<<" "<<v<<" "<<w<<" "<<tests<<" "<<mem.size()<<"\n";
}
