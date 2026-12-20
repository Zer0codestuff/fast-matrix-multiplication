#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct Data{
 int n,d,m;vector<int>P;
 vector<array<short,64>>v;
 vector<array<U,4>>supp;
 vector<vector<int>>rows;
 Data(const char*s){
  ifstream f(s);f>>n>>d>>m;assert(n<=300&&d<=64&&m<=256);P.resize(n);for(int&x:P)f>>x;
  v.resize(n);supp.resize(n);rows.resize(m);
  for(auto &x:v)for(int j=0;j<d;j++)f>>x[j];
  for(int j=0;j<m;j++){int t;f>>t;for(int z=0;z<t;z++){int i;f>>i;rows[j].push_back(i);supp[i][j/64]|=U(1)<<(j%64);}}
 }
 int rank(const array<int,5>&S,int n0)const{
  int b[5][5]={},r=0;
  for(int j=0;j<d;j++){
   int a[5];for(int i=0;i<n0;i++)a[i]=v[S[i]][j];
   for(int z=0;z<n0;z++){
    if(!a[z])continue;
    int g=0;
    for(int k=z;k<n0;k++)g=std::gcd(g,a[k]);
    if(g>1)for(int k=z;k<n0;k++)a[k]/=g;
    if(!b[z][z]){
      for(int k=z;k<n0;k++)b[z][k]=a[k];r++;break;
    }
    int u=a[z],w=b[z][z];g=std::gcd(u,w);u/=g;w/=g;
    for(int k=z;k<n0;k++){long t=long(w)*a[k]-long(u)*b[z][k];assert(t>=-2147483647&&t<=2147483647);a[k]=int(t);}
   }
   if(r==n0)return r;
  }
  return r;
 }
};
int main(int argc,char**argv){
 if(argc!=6)return 2;
 Data D(argv[1]);int lo=atoi(argv[2]),hi=atoi(argv[3]),maxn=atoi(argv[4]),secs=atoi(argv[5]);assert(maxn>=1&&maxn<=5);
 const auto start=chrono::steady_clock::now();
 array<int,6> counts{};uint64_t nstates=0,nrank=0,stops=0;bool end=false;
 int r=lo;
 for(;r<hi && !end;r++){
  unordered_set<U>memo;memo.reserve(10000);
  vector<int>avail(D.m);
  for(int j=0;j<D.m;j++)avail[j]=D.rows[j].end()-upper_bound(D.rows[j].begin(),D.rows[j].end(),r);
  auto dfs=[&](auto &self,array<int,5>S,int n)->void{
   if(end)return;
   U code=0;for(int i=0;i<n;i++)code|=U(S[i]+1)<<(9*i);
   if(memo.size()<2000000&&!memo.insert(code).second)return;
   nstates++;
   if((nstates&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs){end=true;return;}
   array<U,4>seen{},multi{};
   for(int i=0;i<n;i++)for(int k=0;k<4;k++){U w=D.supp[S[i]][k];multi[k]|=seen[k]&w;seen[k]|=w;}
   int q=-1,z=0;
   for(int k=0;k<4;k++)for(U s=seen[k]&~multi[k];s;s&=s-1){
    int j=64*k+countr_zero(s),a=avail[j];
    for(int i=1;i<n;i++)a-=bool(D.supp[S[i]][k]&(U(1)<<(j&63)));
    if(q<0||a<z){q=j;z=a;}
    if(z==0)return;
   }
   if(n==maxn&&q>=0)return;
   if(q<0){
    nrank++;
    if(D.rank(S,n)<n){
     bool minimal=true;
     for(int i=0;i<n&&minimal;i++){
      array<int,5>T{};for(int j=0,t=0;j<n;j++)if(j!=i)T[t++]=S[j];
      if(D.rank(T,n-1)<n-1)minimal=false;
     }
     if(minimal){counts[n]++;cout<<"circuit";for(int i=0;i<n;i++)cout<<" "<<D.P[S[i]];cout<<"\n";}
     return;
    }
    if(n==maxn)return;
   }
   array<bool,300> active{};
   auto descend=[&](int a){
    if(a<=r||active[a]||binary_search(S.begin(),S.begin()+n,a))return;
    active[a]=true;
    array<int,5>T=S;T[n]=a;sort(T.begin(),T.begin()+n+1);
    self(self,T,n+1);
   };
   if(q>=0){for(int a:D.rows[q])descend(a);}
   else {
    for(int k=0;k<4;k++)for(U s=seen[k];s;s&=s-1){
     int j=64*k+countr_zero(s);
     for(int a:D.rows[j])descend(a);
    }
   }
  };
  array<int,5>S{};S[0]=r;
  auto orig=nstates;dfs(dfs,S,1);
  if(!end)cout<<"root "<<r<<" "<<D.P[r]<<" "<<nstates-orig<<"\n";
 }
 cout<<"FINAL "<<(end?"partial":"complete")<<" roots "<<lo<<" "<<(end?r-1:r)<<" of "<<hi
    <<" states "<<nstates<<" rank_tests "<<nrank<<" counts";
 for(int i=1;i<=maxn;i++)cout<<" "<<counts[i];
 cout<<"\n";
}
