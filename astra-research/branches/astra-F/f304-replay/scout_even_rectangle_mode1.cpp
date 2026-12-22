#include <iostream>
#include <fstream>
#include <array>
#include <vector>
#include <cmath>
#include <algorithm>
#include <iomanip>
constexpr int n=8,N=n*n;
using Row=std::array<double,N>;
using Mat=std::array<Row,N>;
struct Edge{int a,b,c,d,s;double v;};
double perron(const Mat& h,Row& v,int cnt){
  double est=0.0;
  Row t;
  for(int z=0;z<cnt;z++){
    double m=0.;
    for(int i=0;i<N;i++){double s=0;for(int j=0;j<N;j++)s+=h[i][j]*v[j];t[i]=s+v[i];m=std::max(m,t[i]);}
    for(int i=0;i<N;i++)v[i]=t[i]/m;
  }
  double u=0.,d=0.;
  for(int i=0;i<N;i++){double s=0;for(int j=0;j<N;j++)s+=h[i][j]*v[j];u+=s*v[i];d+=v[i]*v[i];}
  return u/d;
}
void permat(Mat& h,std::vector<Edge>& e){
 for(auto& k:e){h[k.a][k.b]=h[k.b][k.a]=k.v;h[k.c][k.d]=h[k.d][k.c]=k.s-k.v;}
}
int main(){
 std::ifstream in("f304-replay/probe_macro_even_mode1.gram");
 Mat G,H;
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)in>>G[i][j];
 std::vector<Edge> e;
 for(int i=0;i<n;i++)for(int ip=i+1;ip<n;ip++)for(int j=0;j<n;j++)for(int jp=j+1;jp<n;jp++){
  int a=i*n+j,b=ip*n+jp,c=i*n+jp,d=ip*n+j;
  int s=int(G[a][b]+G[c][d]);
  if(s)e.push_back({a,b,c,d,s,G[c][d]});
 }
 H=G;permat(H,e);Row v;v.fill(1);
 double last=perron(H,v,80),best=last;std::vector<Edge> bestE=e;
 std::cerr<<std::setprecision(16)<<"start "<<std::pow(last/2,.25)<<" edges "<<e.size()<<'\n';
 for(int it=0;it<3000;it++){
   double step=std::min(.15,2.0/(it+11));
   for(auto& k:e){double bv=(v[k.a]*v[k.b] < v[k.c]*v[k.d])?k.s:0;k.v=(1-step)*k.v+step*bv;}
   permat(H,e);
   last=perron(H,v,7);
   if(last<best){best=last;bestE=e;}
   if(it%300==0)std::cerr<<"it "<<it<<' '<<std::pow(last/2,.25)<<" best "<<std::pow(best/2,.25)<<'\n';
 }
 e=bestE;
 constexpr int D=1048576;
 std::ofstream out("f304-replay/optimized_even_allocations_mode1.tsv");
 out<<D<<'\n';
 for(auto& k:e){int q=std::min(k.s*D,std::max(0,int(std::round(k.v*D))));k.v=double(q)/D;out<<k.a<<'\t'<<k.b<<'\t'<<k.c<<'\t'<<k.d<<'\t'<<q<<'\n';}
 permat(H,e);v.fill(1);
 double t=perron(H,v,500);
 std::cerr<<"final approximate "<<std::pow(t/2,.25)<<'\n';
}
