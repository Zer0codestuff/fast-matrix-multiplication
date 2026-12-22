#include <Accelerate/Accelerate.h>
#include <array>
#include <vector>
#include <deque>
#include <cmath>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <iomanip>
constexpr int n=8,N=n*n,D=784;
using Mat=std::array<double,N*N>;
using V=std::array<double,D>;
struct Edge{int a,b,c,d;double s;};
std::array<Edge,D> edges; Mat G;
std::vector<double> work(6400);
double dot(const V&a,const V&b){double x=0;for(int i=0;i<D;i++)x+=a[i]*b[i];return x;}
double value(const V& q,double eps,V*grad,double& lam){
 Mat H=G;
 for(int k=0;k<D;k++){
   auto e=edges[k];
   H[e.a*N+e.b]=H[e.b*N+e.a]=q[k];H[e.c*N+e.d]=H[e.d*N+e.c]=e.s-q[k];
 }
 std::array<double,N> eig,wt;
 __CLPK_integer n0=N,info=0,lw=work.size();
 char uc='U',job=grad?'V':'N';
 dsyev_(&job,&uc,&n0,H.data(),&n0,eig.data(),work.data(),&lw,&info);
 if(info){std::cerr<<"eig error "<<info<<'\n';std::exit(1);}
 lam=eig[N-1];double z=0;
 for(int i=0;i<N;i++){wt[i]=std::exp((eig[i]-lam)/eps);z+=wt[i];}
 if(grad){
   for(int k=0;k<D;k++){
     double s=0;auto e=edges[k];
     for(int i=N-1;i>=0 && wt[i]>1e-18;i--){
       s+=wt[i]*(H[i*N+e.a]*H[i*N+e.b]-H[i*N+e.c]*H[i*N+e.d]);
     }
     (*grad)[k]=2*s/z;
   }
 }
 return lam+eps*std::log(z);
}
int main(){
 std::ifstream in("f304-replay/probe_macro_even.gram");
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)in>>G[i*N+j];
 V q{};
 int k=0;
 for(int i=0;i<n;i++)for(int ip=i+1;ip<n;ip++)for(int j=0;j<n;j++)for(int jp=j+1;jp<n;jp++){
  int a=i*n+j,b=ip*n+jp,c=i*n+jp,d=ip*n+j;
  edges[k]={a,b,c,d,G[a*N+b]+G[c*N+d]};q[k]=G[c*N+d];k++;
 }
 std::cerr<<std::setprecision(16);
 for(double eps:{32.,8.,2.,.5,.125,.03125,.0078125,.001953125}){
  struct Step{V s,y;double r;};
  std::deque<Step> hist;
  V grad;
  double lam,f=value(q,eps,&grad,lam);
  for(int it=0;it<1000;it++){
   V p=grad;
   std::vector<double> as(hist.size());
   for(int j=int(hist.size())-1;j>=0;j--){
     as[j]=hist[j].r*dot(hist[j].s,p);
     for(int l=0;l<D;l++)p[l]-=as[j]*hist[j].y[l];
   }
   double gam=eps*.7;
   if(!hist.empty())gam=dot(hist.back().y,hist.back().s)/dot(hist.back().y,hist.back().y);
   for(auto& x:p)x*=gam;
   for(int j=0;j<int(hist.size());j++){
    double b=hist[j].r*dot(hist[j].y,p);
    for(int l=0;l<D;l++)p[l]+=(as[j]-b)*hist[j].s[l];
   }
   for(auto& x:p)x=-x;
   double d=dot(grad,p);
   if(d>-1e-20)break;
   double step=1;V qq,gg;
   double fq;
   for(;;){
    for(int l=0;l<D;l++)qq[l]=q[l]+step*p[l];
    fq=value(qq,eps,nullptr,lam);
    if(fq<=f+1e-4*step*d || step<1e-10)break;
    step*=.5;
   }
   if(step<1e-10)break;
   fq=value(qq,eps,&gg,lam);
   V s,y;
   for(int l=0;l<D;l++){s[l]=qq[l]-q[l];y[l]=gg[l]-grad[l];}
   double sy=dot(s,y);
   if(sy>1e-18){
    hist.push_back({s,y,1/sy});
    if(hist.size()>12)hist.pop_front();
   }
   f=fq;q=qq;grad=gg;
  }
  std::cerr<<"eps "<<eps<<" f "<<f<<" max eig "<<lam<<" base "<<std::pow(lam/2,.25)<<'\n';
 }
 constexpr long long Den=1048576;
 std::ofstream out("f304-replay/signed_even_allocations.tsv");
 out<<Den<<'\n';
 for(int k=0;k<D;k++){auto e=edges[k];long long r=std::llround(q[k]*Den);q[k]=double(r)/Den;out<<e.a<<'\t'<<e.b<<'\t'<<e.c<<'\t'<<e.d<<'\t'<<r<<'\n';}
 double lam;value(q,.01,nullptr,lam);std::cerr<<"rounded "<<std::pow(lam/2,.25)<<'\n';
}
