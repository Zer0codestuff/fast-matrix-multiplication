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
using u=uint64_t;
using T=array<int,3>;
struct Mat{
 vector<array<u,22>>B;int dim=0,n;
 Mat(int d):B(d),n((d+63)/64){}
 void add(array<u,22> x){
  for(int j=n-1;j>=0;j--)while(x[j]){
   int k=63-__builtin_clzll(x[j]);int z=64*j+k;
   if(B[z][j])for(int i=0;i<=j;i++)x[i]^=B[z][i];else{B[z]=x;++dim;return;}
  }
 }
};
vector<T>Z;mt19937 rng(170515101);
struct K{
 int n,p,den;vector<int>A;array<int,512>code{};vector<vector<vector<int>>>C;int M;
 K(int n0):n(n0),p(n/2),den(n==7?20:70){
  int x=0;for(int i=1;i<(1<<n);i++)if(__builtin_popcount(i)==p+1)code[i]=x++;
  for(int i=1;i<(1<<n);i++)if(__builtin_popcount(i)==p)A.push_back(i);M=A.size()*11;
  C.resize(1<<n,vector<vector<int>>(A.size()));
  for(int a=1;a<(1<<n);a++)for(unsigned j=0;j<A.size();j++){
   int z=a&~A[j];while(z){int k=__builtin_ctz(z);z&=z-1;C[a][j].push_back(11*code[A[j]|(1<<k)]);}
  }
 }
 int evaluate(const vector<int>&L,int m,const vector<int>&P,int stop){
  vector<array<u,22>>rows(M);int b=(m+1)%3,c=(m+2)%3;
  for(int t:L){
   int aa=0;for(unsigned i=0;i<P.size();i++)aa|=__builtin_parity(unsigned(P[i]&Z[t][m]))<<i;
   if(!aa)continue;int f=Z[t][b];u v=Z[t][c];
   while(f){int k=__builtin_ctz(f);f&=f-1;for(unsigned j=0;j<A.size();j++)for(int x:C[aa][j]){
    int i=x/64,s=x%64;auto &W=rows[11*j+k];W[i]^=v<<s;if(s>53)W[i+1]^=v>>(64-s);
   }}
  }
  Mat H(M);for(int j=0;j<M;j++){H.add(rows[j]);if(H.dim>stop*den)return H.dim;}
  return H.dim;
 }
};
int main(int argc,char**argv){
 assert(argc>=5);int seed=stoi(argv[1]),r=stoi(argv[2]),loops=stoi(argv[3]);
 int n;for(int i=0;i<=seed;i++){assert(cin>>n);assert(n==22);Z.resize(n);for(auto&t:Z)for(auto &u:t)cin>>u;}
 set<int>only;
 ifstream f(argv[4]);assert(f);string a;while(f>>a){if(a=="left"){int r,p;f>>r>>p;only.insert(p);}else getline(f,a);}
 K K7(7),K9(9);long long closed=0,left=0,T=0;int goal=r+4;
 for(int p:only)if(__builtin_popcount(p)==r){
  vector<int>L{17,18,19,20,21};for(int j=0;j<17;j++)if(p>>j&1)L.push_back(j);++T;
  bool ok=false;int aa=0,mode=0,d=0;vector<int>W;
  for(int j=0;j<loops&&!ok;j++){
   auto &K=(j%5==4)?K9:K7;int m=j%3;vector<int>P;for(int k=0;k<K.n;k++)P.push_back(rng()%2047+1);
   d=K.evaluate(L,m,P,goal);
   if(d>goal*K.den){ok=true;aa=K.n;mode=m;W=P;}
  }
  if(ok){++closed;cout<<"closed "<<r<<" "<<p<<" a "<<aa<<" mode "<<mode<<" first "<<d;for(int x:W)cout<<" "<<x;cout<<"\n";}
  else{++left;cout<<"left "<<r<<" "<<p<<"\n";}
 }
 cout<<"summary "<<r<<" tested "<<T<<" closed "<<closed<<" left "<<left<<"\n";
}
