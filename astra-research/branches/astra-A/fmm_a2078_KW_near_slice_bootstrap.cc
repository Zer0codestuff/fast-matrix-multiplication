#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <cassert>
#include <chrono>
using namespace std;
using U=uint64_t;
struct X {array<U,3>v{};
 X operator^(const X&b)const{return {{v[0]^b.v[0],v[1]^b.v[1],v[2]^b.v[2]}};}
 int n()const{return __builtin_popcountll(v[0])+__builtin_popcountll(v[1])+__builtin_popcountll(v[2]);}
};
vector<vector<int>> maps_to(int d){
 vector<vector<int>> S;
 if(d==2)for(int a=1;a<4;a++)for(int b=1;b<4;b++)if(a!=b)S.push_back({a,b});
 if(d==3)for(int a=1;a<8;a++)for(int b=1;b<8;b++)if(a!=b)for(int c=1;c<8;c++)if(c!=a&&c!=b&&c!=(a^b))S.push_back({a,b,c});
 return S;
}
vector<vector<int>> bases(int d){
 vector<vector<int>> Q;
 if(d==2)for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)if((a^b)>b)Q.push_back({0,a,b,a^b});
 if(d==3)for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)if((a^b)>b)for(int c=b+1;c<64;c++){
  vector<int> L{0,a,b,a^b,c,a^c,b^c,a^b^c};
  vector<int> S=L;
  sort(S.begin(),S.end());
  if(S[1]!=a||S[2]!=b||S[4]!=c)continue;
  Q.push_back(L);
 }
 return Q;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int d=atoi(argv[2]),h=atoi(argv[3]);if(d<1||d>3||h<0||h>=3)return 3;
 ifstream f(argv[1]);int m,n,p,N;f>>m>>n>>p>>N;assert(N<=192);
 vector<U> G(N);for(int i=0;i<N;i++)for(int j=0;j<3;j++){
  U w;f>>w;if(h==j)G[i]=w;
 }
 array<array<X,64>,64>P{};
 for(int a=1;a<64;a++)for(int b=1;b<64;b++){
  U z=0;for(int u=a;u;u&=u-1)z|=U(b)<<(6*__builtin_ctz(u));
  for(int j=0;j<N;j++)if(__builtin_parityll(z&G[j]))P[a][b].v[j>>6]|=1ULL<<(j&63);
 }
 array<U,193>H{};int best=193;U nodes=0;
 auto record=[&](X x,const vector<int>&u,const vector<int>&v,const vector<int>&y){
  int z=x.n();++H[z];++nodes;
  best=min(best,z);
  if(z<=6*d+6){
   U a=0;
   for(int j=0;j<d;j++)for(int i=u[1<<j];i;i&=i-1)a^=U(v[y[j]])<<(6*__builtin_ctz(i));
   cout<<"near "<<z<<" "<<a<<" "<<x.v[0]<<" "<<x.v[1]<<" "<<x.v[2]<<"\n";
  }
 };
 if(d==1){for(int a=1;a<64;a++)for(int b=1;b<64;b++)record(P[a][b],{0,a},{0,b},{1});}
 if(d==2){
  auto Q=bases(2),K=maps_to(2);cout<<"bases "<<Q.size()<<" maps "<<K.size()<<"\n";
  for(const auto&a:Q)for(const auto&b:Q)for(const auto&f:K)record(P[a[1]][b[f[0]]]^P[a[2]][b[f[1]]],a,b,f);
 }
 if(d==3){
  auto Q=bases(3),K=maps_to(3);cout<<"bases "<<Q.size()<<" maps "<<K.size()<<"\n";
  for(const auto&a:Q)for(const auto&b:Q){
   array<X,8>A{},B{},C{};
   for(int i=1;i<8;i++){A[i]=P[a[1]][b[i]];B[i]=P[a[2]][b[i]];C[i]=P[a[4]][b[i]];}
   for(const auto&f:K)record(A[f[0]]^B[f[1]]^C[f[2]],a,b,f);
  }
 }
 cout<<"end "<<nodes<<" min "<<best<<"\n";
 for(int i=0;i<=N;i++)if(H[i])cout<<i<<" "<<H[i]<<"\n";
}
