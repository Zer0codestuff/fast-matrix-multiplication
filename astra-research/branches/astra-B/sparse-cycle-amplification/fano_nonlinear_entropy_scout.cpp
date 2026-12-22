#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct State {vector<int> H,P; array<vector<int>,7>C; double score=0;};
int main(int argc,char**argv){
 int d=argc>1?atoi(argv[1]):3,n=1<<d;
 int M=argc>2?atoi(argv[2]):2*n,steps=argc>3?atoi(argv[3]):30000,restarts=argc>4?atoi(argv[4]):8;
 int mode=argc>5?atoi(argv[5]):0;
 uint64_t seed=argc>6?strtoull(argv[6],nullptr,10):80221;
 assert(d>=1&&d<=6&&M>=n);
 mt19937_64 rng(seed);
 auto get=[&](int lim){return int(rng()%lim);}; auto u=[&](){return double(rng()>>11)*0x1p-53;};
 vector<double> f(M+1);for(int i=1;i<=M;++i)f[i]=i*log2(i);
 int nh=n*n*n;
 vector<array<int,7>> h(nh);
 for(int j=0;j<nh;++j){int a=j&(n-1),b=(j>>d)&(n-1),c=j>>(2*d);h[j]={a,b,a^b,c,a^c,b^c,a^b^c};}
 auto getscore=[&](const State& s){
  double ans=-4*f[M];
  for(int p:s.P)ans-=3*f[p];
  for(const auto& rr:s.C)for(int v:rr)ans+=f[v];
  return ans;
 };
 auto make=[&](int mode){
  State s; s.H.resize(n);s.P.resize(n); for(auto& rr:s.C)rr.resize(n);
  for(int j=0;j<M;++j)++s.P[(j<n||mode==1)?j%n:get(n)];
  array<int,6> normals{};for(int j=0;j<d;++j)normals[j]=(mode==1?1:get(7)+1);
  for(int t=0;t<n;++t){
   if(mode==0)s.H[t]=get(nh);
   if(mode==1||mode==2)for(int i=0;i<3;i++)for(int j=0;j<d;j++)if(normals[j]>>i&1)s.H[t]|=((t>>j&1)<<(i*d+j));
   for(int a=0;a<7;++a)s.C[a][t^h[s.H[t]][a]]+=s.P[t];
  }
  s.score=getscore(s);return s;
 };
 auto report=[&](const State& s,const char* why,int r,int j){
  cout<<why<<" restart "<<r<<" step "<<j<<" score_per_atom "<<s.score/M<<"\n";
  for(int t=0;t<n;++t) if(s.P[t])cout<<t<<" "<<s.P[t]<<" "<<s.H[t]<<"\n";
  cout.flush();
 };
 State best=make(1);
 report(best,"baseline",-1,-1);
 for(int r=0;r<restarts;r++){
  State s=make(r%3==0?0:2);
  int accepts=0;
  for(int j=0;j<steps;++j){
   double frac=double(j)/steps;
   double T=max(0.06,5.0*exp(-5*frac));
   int t=get(n); double delta=0;
   if(mode==0&&get(5)==0){
    int q=get(n);if(t==q||!s.P[t])continue;
    int p=s.P[t],rr=s.P[q];
    delta-=3*(f[p-1]+f[rr+1]-f[p]-f[rr]);
    for(int a=0;a<7;++a){
     int x=t^h[s.H[t]][a],y=q^h[s.H[q]][a];
     int cx=s.C[a][x],cy=s.C[a][y];
     if(x!=y)delta+=f[cx-1]+f[cy+1]-f[cx]-f[cy];
    }
    if(delta>=0||u()<exp(delta/T)){
     --s.P[t];++s.P[q];
     for(int a=0;a<7;++a){--s.C[a][t^h[s.H[t]][a]];++s.C[a][q^h[s.H[q]][a]];}
     s.score+=delta;++accepts;
    }
   } else {
    int p=s.P[t],cur=s.H[t];
    if(!p){s.H[t]=get(nh);continue;}
    int nn=1;
    if(j%97==0)nn=min(nh,4096);else if(j%7==0)nn=min(nh,16);
    double dbest=-1e30;int hbest=cur;
    for(int l=0;l<nn;l++){
     int key=nn==nh?l:get(nh);
     if(l==0 && j%97!=0)key=cur^(1<<get(3*d));
     double fdelta=0;
     for(int a=0;a<7;++a){
      int x=t^h[cur][a],y=t^h[key][a];
      int cx=s.C[a][x],cy=s.C[a][y];
      if(x!=y)fdelta+=f[cx-p]+f[cy+p]-f[cx]-f[cy];
     }
     if(fdelta>dbest){dbest=fdelta;hbest=key;}
    }
    if(dbest>=0||u()<exp(dbest/T)){
     s.H[t]=hbest;
     for(int a=0;a<7;++a){s.C[a][t^h[cur][a]]-=p;s.C[a][t^h[hbest][a]]+=p;}
     s.score+=dbest;++accepts;
    }
   }
   if(s.score-best.score>1e-8){
    s.score=getscore(s);
    if(s.score-best.score>1e-8){best=s;report(best,"candidate",r,j);if(best.score>1e-7)return 0;}
   }
  }
  cerr<<"restart "<<r<<" accepts "<<accepts<<" final "<<getscore(s)/M<<" best "<<best.score/M<<"\n";
 }
}
