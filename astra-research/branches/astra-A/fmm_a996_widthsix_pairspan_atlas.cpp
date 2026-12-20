#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <vector>
using namespace std;
using A=array<uint32_t,3>;using S=vector<A>;using W=array<uint32_t,22>;
using R=array<uint64_t,8>;
struct Small{
 W p{},c{};
 bool push(uint32_t x,uint32_t y){
  while(x){int k=31-countl_zero(x);if(!p[k]){p[k]=x;c[k]=y;return true;}x^=p[k];y^=c[k];}
  return false;
 }
 uint32_t solve(uint32_t x)const{
  uint32_t y=0;
  while(x){int k=31-countl_zero(x);if(!p[k])return ~uint32_t(0);x^=p[k];y^=c[k];}
  return y;
 }
};
R pairvec(A a,int i,int j){
 R x{};for(uint32_t z=a[i];z;z&=z-1)
  for(uint32_t w=a[j];w;w&=w-1){
   int k=countr_zero(z)*22+countr_zero(w);x[k/64]^=uint64_t(1)<<(k%64);
  }
 return x;
}
int pivot(const R&x){for(int i=7;i>=0;i--)if(x[i])return 64*i+63-countl_zero(x[i]);return -1;}
vector<R> echelon(const vector<R>&X){
 array<R,484>B{};for(R x:X){
  int i;while((i=pivot(x))>=0){
   if(!B[i][i/64]){B[i]=x;break;}
   for(int j=0;j<8;j++)x[j]^=B[i][j];
  }
 }
 vector<R> ret;for(int i=0;i<484;i++)if(B[i][i/64]){
  for(int j=i-1;j>=0;j--)if(B[j][j/64]&&(B[i][j/64]>>(j%64)&1))
   for(int k=0;k<8;k++)B[i][k]^=B[j][k];
  ret.push_back(B[i]);
 }
 return ret;
}
bool one_matrix(const S&s,int i,int j,uint32_t x,uint32_t&u,uint32_t&v){
 W r{};u=v=0;
 for(;x;x&=x-1){int k=countr_zero(x);for(uint32_t b=s[k][i];b;b&=b-1)r[countr_zero(b)]^=s[k][j];}
 for(int z=0;z<22;z++)if(r[z]){
  if(v&&v!=r[z])return false;v=r[z];u|=uint32_t(1)<<z;
 }
 return v!=0;
}
vector<uint32_t> atlas(const S&s,int i,int j){
 W r{};vector<uint32_t>A;
 int nr=0;for(auto u:s)nr=max(nr,32-countl_zero(u[i]));
 uint32_t x=0,lim=uint32_t(1)<<s.size();
 for(uint32_t k=1;k<lim;k++){
  int z=countr_zero(k);x^=uint32_t(1)<<z;
  for(uint32_t b=s[z][i];b;b&=b-1)r[countr_zero(b)]^=s[z][j];
  uint32_t v=0;bool ok=true;
  for(int j=0;j<nr;j++)if(r[j]){
   if(v&&r[j]!=v){ok=false;break;}v=r[j];
  }
  if(ok&&v)A.push_back(x);
 }
 return A;
}
vector<uint32_t> nullspace(const Small&p,int n){
 vector<uint32_t>R={0};
 for(int f=0;f<n;f++)if(!p.p[f]){
  uint32_t x=uint32_t(1)<<f;
  for(int j=0;j<n;j++)if(p.p[j]&&(popcount(p.p[j]&x)&1))x|=uint32_t(1)<<j;
  size_t d=R.size();for(size_t i=0;i<d;i++)R.push_back(R[i]^x);
 }
 return R;
}
S material(const S&s,int ax,int i,int j,const vector<uint32_t>&B,const Small&V,const vector<uint32_t>&Y){
 vector<uint32_t>w(B.size());
 for(size_t t=0;t<Y.size();t++){
  uint32_t x=V.solve(Y[t]);if(x==~uint32_t(0))return {};
  for(;x;x&=x-1)w[countr_zero(x)]|=uint32_t(1)<<t;
 }
 S T;
 for(size_t k=0;k<B.size();k++)if(w[k]){
  A t{};if(!one_matrix(s,i,j,B[k],t[i],t[j]))return {};
  t[ax]=w[k];T.push_back(t);
 }
 return T;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int seconds=atoi(argv[1]);unsigned seed=strtoul(argv[2],nullptr,10);int limit=atoi(argv[3]);
 ifstream a("tmp/FMM-A995-widthsix-binary-export.txt");ifstream f("FMM-A995-widthsix-binary-nearby.txt");
 int J,N;f>>J;a>>N;assert(J==N);
 vector<vector<S>>P(J);
 for(int j=0;j<J;j++){int n,d,m;a>>n>>d;S base(n);
  for(A&t:base)a>>t[0]>>t[1]>>t[2];for(int i=0;i<d;i++){int x;a>>x;}
  sort(base.begin(),base.end());set<S>Q;f>>m;
  for(int i=0;i<m;i++){int z;f>>z;S s(z);for(A&t:s)f>>t[0]>>t[1]>>t[2];
   s.erase(remove_if(s.begin(),s.end(),[](A t){return !t[0]||!t[1]||!t[2];}),s.end());
   if(s.size()==20){sort(s.begin(),s.end());Q.insert(s);}
  }
  Q.erase(base);P[j].push_back(base);for(auto s:Q)P[j].push_back(s);
 }
 mt19937 gen(seed);for(auto &u:P)shuffle(u.begin()+1,u.end(),gen);
 const auto start=chrono::steady_clock::now();
 vector<array<set<vector<R>>,3>>seen(J);int variants=0,charts=0;uint64_t tested=0,totalrank1=0;
 // Test every archived 20-term state's paired rank before expensive pair atlases.
 for(int j=0;j<J;j++)for(const auto&s:P[j])for(int a=0;a<3;a++){
  int u=(a+1)%3,v=(a+2)%3;vector<R>X;for(A t:s)X.push_back(pairvec(t,u,v));
  if(echelon(X).size()<20){cout<<"DEPENDENT_PAIR "<<j<<" "<<a<<" "<<s.size()<<"\n";for(A t:s)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";return 0;}
 }
 for(int k=0;k<limit;k++)for(int j=0;j<J;j++){
  if(j==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>=seconds)goto done;
  if((int)P[j].size()<=k)continue;const S&s=P[j][k];assert(s.size()==20);variants++;
  for(int a=0;a<3;a++){
   int u=(a+1)%3,v=(a+2)%3;vector<R>X;for(A t:s)X.push_back(pairvec(t,u,v));
   auto E=echelon(X);
   // Exact dependence of paired columns: a replayable direct saving if encountered.
   if(E.size()<20){cout<<"DEPENDENT_PAIR "<<j<<" "<<a<<" "<<s.size()<<"\n";for(A t:s)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";return 0;}
   if(!seen[j][a].insert(std::move(E)).second)continue;
   charts++;
   auto Z=atlas(s,u,v);totalrank1+=Z.size();
   Small yp;vector<uint32_t>Y(22);
   for(int i=0;i<20;i++)for(uint32_t x=s[i][a];x;x&=x-1)Y[countr_zero(x)]^=uint32_t(1)<<i;
   for(uint32_t y:Y)yp.push(y,0);
   auto K=nullspace(yp,20);
   for(uint32_t h:K)if(h){
    tested++;Small R;vector<uint32_t>B;
    for(uint32_t p:Z)if(!(popcount(p&h)&1)&&R.push(p,uint32_t(1)<<B.size()))B.push_back(p);
    if(B.empty())continue;
    auto T=material(s,a,u,v,B,R,Y);
    if(!T.empty()&&T.size()<20){cout<<"CANDIDATE "<<j<<" "<<a<<" "<<T.size()<<"\n";
     for(A t:T)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";return 0;}
   }
  }
 }
 done:
 cout<<"NO_CANDIDATE variants "<<variants<<" distinct_pair_spans "<<charts<<" atlas_rankone_count "<<totalrank1
     <<" tested_hyperplanes "<<tested<<"\n";
 for(int j=0;j<J;j++)cout<<j<<" "<<P[j].size()<<" "<<seen[j][0].size()<<" "<<seen[j][1].size()<<" "<<seen[j][2].size()<<"\n";
}
