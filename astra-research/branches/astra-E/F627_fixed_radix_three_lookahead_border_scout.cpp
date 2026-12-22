#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <queue>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<int,3>;
static int L[3][4][512][512];
static bool alive(int a,int b,int c){
 if(!(a&&b&&c))return false;
 for(int i=0;i<3;i++)for(int k=0;k<3;k++)for(int j=0;j<3;j++)
   if((a>>(3*i+k)&1)&&(b>>(3*k+j)&1)&&(c>>(3*j+i)&1))return true;
 return false;
}
int main(int argc,char**argv){
 vector<P> ts;
 {ifstream in("F627_SMIRNOV20_SUPPORT.tsv");P x;while(in>>x[0]>>x[1]>>x[2])ts.push_back(x);}
 int Marker[3]={3,3,3};
 if(argc>3)for(int g=0;g<3;g++)Marker[g]=atoi(argv[1+g]);
 for(int g=0;g<3;g++)for(int cc=0;cc<4;cc++)for(int P0=0;P0<512;P0++){
   int J[9]={};int mk=Marker[g];
   for(int a=0;a<9;a++)for(int r=0;r<9;r++){
      int cur=3*((a/3 + ((cc>>1)?r/3:0))%3)+(a%3+((cc&1)?r%3:0))%3;
      if((P0>>cur&1)&&!(r==mk&&cur==mk))J[a]|=1<<r;
   }
   for(int m=1;m<512;m++){int bit=__builtin_ctz(m);L[g][cc][P0][m]=L[g][cc][P0][m^(1<<bit)]|J[bit];}
 }
 vector<P> perms;P P0={0,1,2};do{perms.push_back(P0);}while(next_permutation(P0.begin(),P0.end()));
 vector<array<int,20>> E;
 vector<int> Q;
 unordered_map<int,int>M;
 double best=1e3;
 for(int ha=0;ha<6;ha++)for(int hb=0;hb<6;hb++)for(int hc=0;hc<6;hc++)for(int cc=0;cc<8;cc++){
   int xc=cc>>2,yc=cc>>1&1,zc=cc&1;int C[3]={2*xc+yc,2*yc+zc,2*zc+xc};
   P A[3]={perms[ha],perms[hb],perms[hc]};
   vector<P> U;
   for(const auto&A0:ts){
      P Z={0,0,0};
      for(int g=0;g<3;g++)for(int i=0;i<9;i++)if(A0[g]>>i&1){
         int j=3*A[g][i/3]+A[(g+1)%3][i%3];
         Z[g]|=1<<j;
      }
      U.push_back(Z);
   }
   M.clear();E.clear();Q.clear();
   int s0=(1<<27)-1;M[s0]=0;Q.push_back(s0);
   bool cap=false;
   for(int i=0;i<int(Q.size());i++){
     if(Q.size()>150000){cap=true;break;}
     int s=Q[i],p[3]={s>>18,s>>9&511,s&511};
     array<int,20>X0;X0.fill(-1);
     for(int t=0;t<int(U.size());t++){
       int aa=L[0][C[0]][p[0]][U[t][0]],bb=L[1][C[1]][p[1]][U[t][1]],cc0=L[2][C[2]][p[2]][U[t][2]];
       if(!alive(aa,bb,cc0))continue;
       int z0=(aa<<18)|(bb<<9)|cc0;
       auto [j,ok]=M.emplace(z0,int(Q.size()));if(ok)Q.push_back(z0);
       X0[t]=j->second;
     }
     E.push_back(X0);
   }
   if(cap)continue;
   vector<double>v(Q.size(),1),w(Q.size());double z=0;
   for(int k=0;k<200;k++){
     for(int i=0;i<int(Q.size());i++){double q=0;for(int j:E[i])if(j>=0)q+=v[j];w[i]=q;}
     z=w[0];for(int i=0;i<int(Q.size());i++)v[i]=w[i]/z;
   }
   double upper=0,lower=1e100;
   for(int i=0;i<int(Q.size());i++){
     double x=0;for(int j:E[i])if(j>=0)x+=v[j];upper=max(upper,x/v[i]);lower=min(lower,x/v[i]);
   }
   if(upper<best-1e-8){
     best=upper;
     cout<<setprecision(16)<<"best "<<z<<" bounds "<<lower<<" "<<upper<<" state count "<<Q.size()<<" perm "<<ha<<" "<<hb<<" "<<hc<<" c "<<cc<<endl;
     ofstream f("F627_SMIRNOV20_LOOKAHEAD_SCOUT_BEST.tsv");
     f<<Q.size()<<" "<<ha<<" "<<hb<<" "<<hc<<" "<<cc<<" "<<Marker[0]<<" "<<Marker[1]<<" "<<Marker[2]<<endl;
     for(int i=0;i<int(Q.size());i++){
       f<<Q[i]<<" "<<setprecision(17)<<v[i];
       for(int j:E[i])f<<" "<<j;f<<endl;
     }
   }
 }
}
