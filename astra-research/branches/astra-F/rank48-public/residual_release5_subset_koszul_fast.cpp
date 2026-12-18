#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <fstream>
#include <set>
using namespace std;
using u=__uint128_t;
using T=array<int,3>;
struct Mat{
 array<u,128>B{};int dim=0;
 int top(u x){uint64_t y=x>>64;return y?127-__builtin_clzll(y):63-__builtin_clzll(uint64_t(x));}
 void add(u x){while(x){int k=top(x);if(B[k])x^=B[k];else{B[k]=x;++dim;return;}}}
};
vector<T>Z;mt19937 rng(4971323);
struct K{
 int n,p,den;vector<int>A;array<int,32>code{};array<array<u,10>,32>C{};int M;
 K(int n0):n(n0),p(n/2),den(n==3?2:6){
  int x=0;for(int i=1;i<(1<<n);i++)if(__builtin_popcount(i)==p+1)code[i]=x++;
  for(int i=1;i<(1<<n);i++)if(__builtin_popcount(i)==p)A.push_back(i);M=A.size()*11;
  for(int a=1;a<(1<<n);a++)for(unsigned j=0;j<A.size();j++){
   int z=a&~A[j];u w=0;while(z){int k=__builtin_ctz(z);z&=z-1;w|=u(1)<<(11*code[A[j]|(1<<k)]);}C[a][j]=w;
  }
 }
 int evaluate(const vector<int>&L,int m,const vector<int>&P,int *stop){
  array<u,110>rows{};int b=(m+1)%3,c=(m+2)%3;
  for(int t:L){
   int aa=0;for(unsigned i=0;i<P.size();i++)aa|=__builtin_parity(unsigned(P[i]&Z[t][m]))<<i;
   if(!aa)continue;int f=Z[t][b];u v=Z[t][c];
   while(f){int k=__builtin_ctz(f);f&=f-1;for(unsigned j=0;j<A.size();j++){
    // Form the same unshifted c-vector in each nonzero wedge-output lane.
    u W=C[aa][j],sum=0;while(W){uint64_t lo=W;int z=lo?__builtin_ctzll(lo):64+__builtin_ctzll(uint64_t(W>>64));W&=W-1;sum|=v<<z;}
    rows[11*j+k]^=sum;
   }}
  }
  Mat H;for(int j=0;j<M;j++){H.add(rows[j]);if(stop && H.dim>(*stop)*den)return H.dim;}
  return H.dim;
 }
};
int main(int argc,char**argv){
 int seed=argc>1?stoi(argv[1]):0,r=argc>2?stoi(argv[2]):9,loops=argc>3?stoi(argv[3]):24;
 int n;for(int i=0;i<=seed;i++){assert(cin>>n);assert(n==22);Z.resize(n);for(auto&t:Z)for(auto &u:t)cin>>u;}
 set<int>only;
 if(argc>4){ifstream f(argv[4]);assert(f);string x;while(f>>x){if(x=="left"){int r,p;f>>r>>p;only.insert(p);}else getline(f,x);}}
 K K3(3),K5(5);long long closed=0,left=0,T=0;int goal=r+4;
 for(int p=0;p<(1<<17);p++)if(__builtin_popcount(p)==r&&(argc<=4||only.count(p))){
  vector<int>L{17,18,19,20,21};for(int j=0;j<17;j++)if(p>>j&1)L.push_back(j);++T;
  bool ok=false;int aa=0,mode=0,d=0;vector<int>W;
  for(int j=0;j<loops&&!ok;j++){
   auto &K=(j%5==4)?K3:K5;int m=j%3;vector<int>P;for(int k=0;k<K.n;k++)P.push_back(rng()%2047+1);
   d=K.evaluate(L,m,P,&goal);
   if(d>goal*K.den){ok=true;aa=K.n;mode=m;W=P;}
  }
  if(ok){++closed;cout<<"closed "<<r<<" "<<p<<" a "<<aa<<" mode "<<mode<<" first "<<d;for(int x:W)cout<<" "<<x;cout<<"\n";}
  else{++left;cout<<"left "<<r<<" "<<p<<"\n";}
 }
 cout<<"summary "<<r<<" tested "<<T<<" closed "<<closed<<" left "<<left<<"\n";
}
