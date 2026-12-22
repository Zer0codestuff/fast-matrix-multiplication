#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct Basis {array<int,7> u;};
int main(int argc,char**argv){
 int d=argc>1?atoi(argv[1]):3,n=1<<d;
 int budget=argc>2?atoi(argv[2]):64;
 uint64_t seed=argc>3?strtoull(argv[3],nullptr,10):80221;
 assert(d==3||d==4);
 int poly=d==3?11:19;
 auto mul=[&](int a,int b){int p=0;for(;b;b>>=1){if(b&1)p^=a;a<<=1;if(a&n)a^=poly;}return p;};
 mt19937_64 rng(seed);
 vector<Basis> bases;int N=n*n;
 for(int a=1;a<N;++a)for(int b=a+1;b<N;++b)if((a^b)>b)
  for(int c=b+1;c<N;++c)if(c!=(a^b)&&(a^c)>c&&(b^c)>c&&(a^b^c)>c)
    bases.push_back({{a,b,a^b,c,a^c,b^c,a^b^c}});
 cout<<"dimensions "<<d<<" exact count of role spaces per sample "<<bases.size()<<"\n";
 long long checks=0;double best=0;
 vector<int> p(n,1),f0(n),f1(n);vector<double> role(N);
 for(int j=0;j<budget;++j){
  int e0=1+j%(n-1),e1=1+j/(n-1)%(n-1);
  auto get=[&](){return rng()%n;};
  for(int t=0;t<n;++t){
   f0[t]=1;for(int e=0;e<e0;++e)f0[t]=mul(f0[t],t);
   f1[t]=1;for(int e=0;e<e1;++e)f1[t]=mul(f1[t],t);
   if(j>=(n-1)*(n-1)){f0[t]=get();f1[t]=get();}
  }
  for(int k=0;k<4;k++){
   fill(p.begin(),p.end(),1);
   if(k)for(int w=0;w<4*n;++w)p[get()]+=1+(rng()&7);
   int M=0;for(int x:p)M+=x;
   vector<double> f(M+1);for(int i=1;i<=M;++i)f[i]=i*log2(i);
   double pt=0;for(int x:p)pt+=f[x];
   for(int a=0;a<N;++a){
    int c=a&(n-1),e=a>>d;
    int h[16]={};
    for(int t=0;t<n;++t)h[t^mul(c,f0[t])^mul(e,f1[t])]+=p[t];
    role[a]=0;for(int l=0;l<n;++l)role[a]+=f[h[l]];
   }
   for(auto b:bases){
    double g=-4*f[M]-3*pt;for(int a:b.u)g+=role[a];g/=M;++checks;
    if(g>best+1e-8){
     cout<<setprecision(17)<<"candidate "<<g<<" j="<<j<<" M="<<M<<" out:";
     for(int x:b.u)cout<<" "<<x;cout<<"\n";
     for(int t=0;t<n;++t)cout<<t<<" "<<p[t]<<" "<<f0[t]<<" "<<f1[t]<<"\n";
     return 0;
    }
   }
  }
 }
 cout<<"checks "<<checks<<" uniform+weighted no violation; reference zero "<<best<<"\n";
}
