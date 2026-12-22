#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <cmath>
#include <cstdint>
#include <random>
#include <iomanip>
constexpr int n=64;
using Assign=std::array<int,7>;
using R16=std::array<int,16>;
struct Sp{uint16_t pos;uint8_t v;};
std::vector<Sp> C[7][16][64];
double test(const Assign& g,int w,int iter){
 double B[n*n]{};
 for(int t=0;t<7;t++)for(auto c:C[t][g[t]][w])B[c.pos]+=c.v;
 double v[n],u[n],t[n], norm=0., rai=0.;
 for(int i=0;i<n;i++)v[i]=1;
 for(int k=0;k<iter;k++){
  for(int j=0;j<n;j++)t[j]=0.;
  for(int i=0;i<n;i++){
   double a=0.;for(int j=0;j<n;j++)a+=B[i*n+j]*v[j];
   u[i]=a;for(int j=0;j<n;j++)t[j]+=B[i*n+j]*a;
  }
  norm=0.;rai=0.;double sq=0.;
  for(int j=0;j<n;j++){norm=std::max(norm,t[j]);rai+=t[j]*v[j];sq+=v[j]*v[j];}
  if(!norm)return 0.;
  for(int j=0;j<n;j++)v[j]=t[j]/norm;
  rai/=sq;
 }
 return rai; // squared operator lower estimate
}
std::array<int,64> ord;
double score(const Assign&g,int it,double cutoff=1e10){
 double z=0.;
 for(int w:ord){z=std::max(z,test(g,w,it));if(z>=cutoff)return z;}
 return z;
}
int main(){
 int E[16][16][16],U[7][4],V[7][4],W[7][4];
 std::ifstream in("f307-replay/macro_inputs.txt");
 for(auto& row:U)for(auto& x:row)in>>x;
 for(auto& row:V)for(auto& x:row)in>>x;
 for(auto& row:W)for(auto& x:row)in>>x;
 for(auto& M:E)for(auto& row:M)for(auto& x:row)in>>x;
 for(int t=0;t<7;t++)for(int gg=0;gg<16;gg++){
   int g1=gg/4,g2=gg%4, pa1=g1/2,pa2=g2/2,pb1=g1%2,pb2=g2%2;
   int pa=8*pa1+2*pa2,pb=4*pb1+pb2,pc=4*(2*pb1+pa1)+2*pb2+pa2;
   for(int w=0;w<64;w++)if(int wo=std::abs(W[t][w/16]))for(int i=0;i<64;i++)
     if(int ui=std::abs(U[t][i/16]))for(int j=0;j<64;j++)
     if(int vj=std::abs(V[t][j/16])){
       int v=wo*ui*vj*E[(w%16)^pc][(i%16)^pa][(j%16)^pb];
       if(v)C[t][gg][w].push_back({uint16_t(i*64+j),uint8_t(v)});
     }
 }
 int idx=0;for(int k:{0,3,1,2})for(int j=0;j<16;j++)ord[idx++]=k*16+j;
 std::mt19937 rng(307);double best=1e9;Assign bestg{};
 for(int re=0;re<48;re++){
  Assign g{};
  if(re==0){g={0,3,2,3,2,1,1}; for(auto& x:g)x*=4;}
  else if(re%3==0){g=bestg;for(int q=0;q<2;q++)g[1+rng()%6]=rng()%16;}
  else for(int t=1;t<7;t++)g[t]=rng()%16;
  double a=score(g,9);
  for(int rounds=0;rounds<4;rounds++){
   std::array<int,6> choices={1,2,3,4,5,6};std::shuffle(choices.begin(),choices.end(),rng);
   double prev=a;
   for(int t:choices){
    int cur=g[t],b=cur;
    for(int c=0;c<16;c++)if(c!=cur){g[t]=c;double z=score(g,9,a);if(z<a){a=z;b=c;}}
    g[t]=b;
   }
   if(a==prev)break;
  }
  if(a<best){
   double b=score(g,30);if(b<best){best=b;bestg=g;
    std::cout<<std::setprecision(16)<<"best "<<std::pow(best,1.0/6)<<" g ";for(auto x:g)std::cout<<x<<' ';std::cout<<std::endl;}
  }
 }
 std::cout<<std::setprecision(16)<<"final "<<std::pow(score(bestg,100),1.0/6)<<" g ";for(auto x:bestg)std::cout<<x<<' ';std::cout<<std::endl;
}
