#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <vector>
using namespace std;
using Vec=vector<double>;
struct Edge{int a,b;};
struct Unit{array<vector<Edge>,3> m;};
struct Problem{
 array<int,3>d;array<array<int,2>,3> pos;int nv=0;
 vector<Unit> units;
 bool read(){int r;if(!(cin>>d[0]>>d[1]>>d[2]>>r))return false;
  for(int h=0;h<3;h++){pos[h][0]=nv;nv+=d[h];pos[h][1]=nv;nv+=d[(h+1)%3];}
  units.resize(r);
  for(auto &t:units)for(int h=0;h<3;h++){
   int k;cin>>k;for(int z=0;z<k;z++){int a,b;cin>>a>>b;t.m[h].push_back({pos[h][0]+a,pos[h][1]+b});}
  }return (bool)cin;
 }
 double calc(const Vec&x,double tau,double eps,Vec*grad,Vec*ent=nullptr)const{
  if(grad)fill(grad->begin(),grad->end(),0);if(ent)ent->assign(3,0);
  vector<double> scores(units.size());vector<array<double,3>> maxs(units.size());vector<array<double,3>> sums(units.size());
  double m=-1e30;
  for(size_t t=0;t<units.size();t++){
   double v=0;
   for(int h=0;h<3;h++){
    const auto& B=units[t].m[h];double a=-1e30;
    for(auto z:B)a=max(a,x[z.a]+x[z.b]);
    maxs[t][h]=a;double b=0;
    if(eps>0){for(auto z:B)b+=exp((x[z.a]+x[z.b]-a)/eps);v+=a+eps*log(b);}else v+=a;
    sums[t][h]=b;
   }m=max(m,v);scores[t]=v;
  }
  double Z=0;for(auto u:scores)Z+=exp(u-m);double obj=m+log(Z);
  if(grad){
   for(size_t t=0;t<units.size();t++){
    double f=exp(scores[t]-m)/Z;
    for(int h=0;h<3;h++){
     double a=maxs[t][h];const auto&B=units[t].m[h];
     if(eps>0){for(auto z:B){double q=f*exp((x[z.a]+x[z.b]-a)/eps)/sums[t][h];(*grad)[z.a]+=q;(*grad)[z.b]+=q;}}
     else for(auto z:B)if(x[z.a]+x[z.b]==a){(*grad)[z.a]+=f;(*grad)[z.b]+=f;break;}
    }
   }
  }
  for(int h=0;h<3;h++){
   int i0=pos[h][0],i1=pos[(h+2)%3][1];double M=-1e30;for(int j=0;j<d[h];j++)M=max(M,(x[i0+j]+x[i1+j])/tau);
   double a=0;for(int j=0;j<d[h];j++)a+=exp((x[i0+j]+x[i1+j])/tau-M);
   obj-=tau*(M+log(a));
   if(grad||ent)for(int j=0;j<d[h];j++){
    double L=(x[i0+j]+x[i1+j])/tau-M-log(a),u=exp(L);
    if(grad){(*grad)[i0+j]-=u;(*grad)[i1+j]-=u;}
    if(ent)(*ent)[h]-=u*L;
   }
  }
  return obj;
 }
 void center(Vec&x)const{
  for(int h=0;h<3;h++)for(int k=0;k<2;k++){
   int o=pos[h][k],n=d[(h+k)%3];double a=0;for(int j=0;j<n;j++)a+=x[o+j];a/=n;
   for(int j=0;j<n;j++)x[o+j]=clamp(x[o+j]-a,-13.,13.);
  }
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 4;int iters=atoi(argv[1]),seeds=atoi(argv[2]);double exponent=atof(argv[3]);mt19937_64 rng(strtoull(argv[4],nullptr,10));normal_distribution<double> gauss;
 Problem P;if(!P.read())return 2;double tau=exponent/3;double best=1e30;Vec x0(P.nv),bestent;
 cout<<setprecision(17);
 for(int s=0;s<seeds;s++){
  Vec x(P.nv),m(P.nv),v(P.nv),g(P.nv);
  double amp=s==0?0:s%4==0?2:s%4==1?.08:s%4==2?.4:1;
  for(auto &y:x)y=amp*gauss(rng);
  if(s>seeds/2&&best<.1)for(int j=0;j<P.nv;j++)x[j]=x0[j]+.1*gauss(rng);
  P.center(x);
  double mscale=1,vscale=1;
  for(int k=0;k<iters;k++){
   double a=1.-double(k)/iters;double eps=.015+.22*a*a*a;
   P.calc(x,tau,eps,&g);mscale*=.87;vscale*=.98;double step=.018+.07*a;
   for(int i=0;i<P.nv;i++){
    m[i]=.87*m[i]+.13*g[i];v[i]=.98*v[i]+.02*g[i]*g[i];
    x[i]-=step*m[i]/(1-mscale)/(sqrt(v[i]/(1-vscale))+1e-8);
   }P.center(x);
   if(k%14==0||k==iters-1){Vec ent;double val=P.calc(x,tau,0,nullptr,&ent);
    double sum=0;for(double a:ent)sum+=a;
    if(val<best&&sum>.10){best=val;x0=x;bestent=ent;}
   }
  }
  cout<<"start "<<s<<" "<<best<<"\n";
 }
 cout<<"best "<<exponent<<" "<<best;for(double v:bestent)cout<<" "<<v;cout<<"\n";
 cout<<"weights";for(double x:x0)cout<<" "<<x;cout<<"\n";
 return 0;
}
