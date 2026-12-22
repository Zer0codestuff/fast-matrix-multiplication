#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
struct Atom{int x[3];};
uint16_t active[3][256],val[3][256][256];
int T[8][8][8];
uint64_t nodes=0;
array<int,8> inverse(array<int,8>M){
 for(int i=0;i<8;i++)M[i]|=1<<(8+i);
 for(int j=0;j<8;j++){
  int i=j;while(i<8 && !(M[i]>>j&1))i++;
  assert(i<8);
  swap(M[i],M[j]);
  for(int k=0;k<8;k++)if(k!=j && M[k]>>j&1)M[k]^=M[j];
 }
 for(int i=0;i<8;i++){assert((M[i]&255)==(1<<i));M[i]>>=8;}
 return M;
}
vector<vector<uint64_t>> edge;
bool adj(int a,int b){return edge[a][b/64]>>(b%64)&1;}
vector<pair<int,int>> color(vector<int> X){
 vector<pair<int,int>> Z;int c=0;
 while(!X.empty()){
  vector<int> front, rest;
  ++c;
  for(int a:X){
   bool okay=true;
   for(int b:front)if(adj(a,b)){okay=false;break;}
   if(okay){front.push_back(a);Z.emplace_back(a,c);}
   else rest.push_back(a);
  }
  X=std::move(rest);
 }
 return Z;
}
bool dfs(const vector<int>&X,int n){
 nodes++;
 if(n==0)return true;
 if((int)X.size()<n)return false;
 auto Z=color(X);
 for(int i=(int)Z.size()-1;i>=0;i--){
  auto [a,c]=Z[i];
  if(c<n)return false;
  vector<int> Y;
  for(int j=0;j<i;j++)if(adj(a,Z[j].first))Y.push_back(Z[j].first);
  if(dfs(Y,n-1))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 ifstream t(argv[1]);
 for(int a=0;a<8;a++)for(int b=0;b<8;b++){
  int u;if(!(t>>u)||u<0||u>255)return 2;
  for(int c=0;c<8;c++)T[a][b][c]=u>>c&1;
 }
 vector<int>A[3];ifstream p(argv[2]);
 for(int a=0;a<3;a++){
  int n,m;
  if(!(p>>n)||n!=208)return 2;
  A[a].resize(n);
  for(int&u:A[a])if(!(p>>u)||u<1||u>255)return 2;
  if(!is_sorted(A[a].begin(),A[a].end())||adjacent_find(A[a].begin(),A[a].end())!=A[a].end())return 2;
  if(!(p>>m)||m!=12)return 2;
  for(int q=0;q<m;q++){
   int u;if(!(p>>u)||u<1||u>255)return 2;
   array<int,8>M={};
   for(int i=0;i<8;i++)for(int j=0;j<8;j++)for(int k=0;k<8;k++){
    int g[3]={};g[a]=i;g[(a+1)%3]=j;g[(a+2)%3]=k;
    if((u>>i&1)&&T[g[0]][g[1]][g[2]])M[j]^=1<<k;
   }
   auto N=inverse(M);
   for(int v=1;v<256;v++){
    if(__builtin_parity(v&u))active[a][v]|=1<<q;
    int x=0;for(int j=0;j<8;j++)if(__builtin_parity(v&N[j]))x|=1<<j;
    for(int w=1;w<256;w++)if(__builtin_parity(w&x))val[a][v][w]|=1<<q;
   }
  }
 }
 vector<Atom> atoms;
 for(int x:A[0])for(int y:A[1])for(int z:A[2]){
  int u[3]={x,y,z};bool ok=true;
  for(int a=0;a<3;a++)if(active[a][u[a]]&~val[a][u[(a+1)%3]][u[(a+2)%3]]){ok=false;break;}
  if(ok)atoms.push_back({{x,y,z}});
 }
 const int n=atoms.size();
 edge.resize(n,vector<uint64_t>((n+63)/64,0));
 uint64_t E=0;
 vector<int> deg(n);
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  bool ok=true;auto &x=atoms[i].x;auto &y=atoms[j].x;
  for(int a=0;a<3;a++){
   int b=(a+1)%3,c=(a+2)%3;
   if(active[a][x[a]]&active[a][y[a]]&(val[a][x[b]][y[c]]|val[a][y[b]][x[c]])){ok=false;break;}
  }
  if(ok){edge[i][j/64]|=1ull<<(j%64);edge[j][i/64]|=1ull<<(i%64);++E;++deg[i];++deg[j];}
 }
 cerr<<"atoms "<<n<<" edges "<<E<<endl;
 int maxc=0;
 for(int j=0;j<n;j++){
  vector<int> X;
  for(int i=j+1;i<n;i++)if(adj(i,j))X.push_back(i);
  sort(X.begin(),X.end(),[&](int a,int b){return deg[a]>deg[b]||(deg[a]==deg[b]&&a<b);});
  if(X.empty())continue;
  auto Z=color(X);maxc=max(maxc,Z.back().second);
  if(Z.back().second>=15 && dfs(X,15)){cerr<<"16 clique found at root "<<j<<endl;return 1;}
 }
 cerr<<"NO size 16 clique; max single rooted neighbor coloring "<<maxc<<" DFS nodes "<<nodes<<endl;
}
