#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#include <cmath>
using namespace std;
static constexpr int H=336*8;
typedef array<array<array<int,8>,8>,336> Mode;
typedef array<Mode,3> Chart;
typedef array<array<array<long long,8>,8>,3> Gauge;
struct M{int a,i,j,k;};
int penalty(int x,int flavor){
 int a=abs(x);
 if(a<=1)return 0;
 int z=a-1;
 if(flavor==0)return 5+z*z;
 if(flavor==1)return 1+z*z;
 if(flavor==2)return 9+z;
 return 2+z;
}
long long energy(const Chart &C,int f){
 long long s=0;for(auto &A:C)for(auto &M:A)for(auto &R:M)for(auto v:R)s+=penalty(v,f);
 return s;
}
long long delta(const Chart&C,M m,int f){
 int s=0;auto &A=C[m.a];auto &B=C[(m.a+2)%3];
 for(int t=0;t<336;++t)for(int j=0;j<8;++j){
   s+=penalty(A[t][m.i][j]+m.k*A[t][m.j][j],f)-penalty(A[t][m.i][j],f);
   s+=penalty(B[t][j][m.j]-m.k*B[t][j][m.i],f)-penalty(B[t][j][m.j],f);
 }
 return s;
}
void move(Chart &C,Gauge &G,M m){
 auto &A=C[m.a];auto &B=C[(m.a+2)%3];
 for(int t=0;t<336;++t)for(int j=0;j<8;++j){
   A[t][m.i][j]+=m.k*A[t][m.j][j];B[t][j][m.j]-=m.k*B[t][j][m.i];
 }
 for(int j=0;j<8;++j)G[m.a][m.i][j]+=m.k*G[m.a][m.j][j];
}
int main(int argc,char **argv){
 int f0=argc>1?atoi(argv[1]):0,limit=argc>2?atoi(argv[2]):20,steps=argc>3?atoi(argv[3]):700;
 int q=argc>4?atoi(argv[4]):0;
 Chart C0,C,Cbest;Gauge G0{},G,Gbest;
 for(auto &A:C0)for(auto &M:A)for(auto &R:M)for(auto &u:R)cin>>u;
 for(auto &G:G0)for(int i=0;i<8;++i)G[i][i]=1;
 Gbest=G0;Cbest=C0;
 vector<M> L;
 for(int a=0;a<3;++a)for(int i=0;i<8;++i)for(int j=0;j<8;++j)if(i!=j)
   for(int k:{-2,-1,1,2})L.push_back({a,i,j,k});
 mt19937 gen(10941111+f0+q*987);
 uniform_real_distribution<double> real(0.,1.);
 auto measure=[](const Chart&C){
    long long def=0,maxv=0;for(auto&M:C)for(auto&A:M)for(auto& R:A)for(auto u:R){def+=abs(u)>1;maxv=max(maxv,(long long)abs(u));}
    return make_pair(def,maxv);
 };
 auto best=measure(C0);
 for(int z=0;z<limit;++z){
  C=Cbest;G=Gbest;
  int f=(f0+(z%3==2 ?z/3:0))%4;
  long long E=energy(C,f);int stuck=0,skip=-1;
  for(int s=0;s<steps;++s){
    int uid=-1;long long bd=1LL<<60;
    if(stuck<3 || s%13==0){
      int d=gen()%L.size();
      for(int p=0;p<(int)L.size();++p){
        int u=(p+d)%L.size();if(u==skip)continue;
        int dec=delta(C,L[u],f);
        if(dec<bd){bd=dec;uid=u;}
      }
      if(bd>0 || bd==0)++stuck;else stuck=0;
    }
    if(uid<0 || (bd>0 && stuck>2)){
      uid=gen()%L.size();bd=delta(C,L[uid],f);
    }
    double T=(12.+(z%7)*7.)*(1.-0.65*s/double(steps));
    if(bd<=0 || real(gen)<exp(-bd/T) || (s%50==49&&bd<150)){
      move(C,G,L[uid]);E+=bd;skip=uid^3;
      if(s%31==0)assert(E==energy(C,f));
      auto cur=measure(C);
      if(cur<best){best=cur;Gbest=G;Cbest=C;cout<<z<<" "<<s<<" "<<best.first<<" "<<best.second<<"\n";}
      if(!best.first)break;
    }
    if(E>500000||stuck>30)break;
  }
  if(!best.first)break;
 }
 cout<<"result "<<best.first<<" "<<best.second<<"\n";
 for(auto &X:Gbest){for(auto&R:X){for(auto v:R)cout<<v<<" ";cout<<"\n";}}
}
