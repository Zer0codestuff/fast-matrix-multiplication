#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#include <chrono>
#include <cstdlib>
using namespace std;
using K=uint64_t;
struct B {
 array<K,4> v{};
 void add(int x){v[x/64]|=K(1)<<(x%64);}
 void rem(int x){v[x/64]&=~(K(1)<<(x%64));}
 bool has(int x)const{return v[x/64]>>(x%64)&1;}
 int first()const{for(int j=0;j<4;j++)if(v[j])return 64*j+__builtin_ctzll(v[j]);return -1;}
 int size()const{int s=0;for(auto u:v)s+=__builtin_popcountll(u);return s;}
 void maskout(B x){for(int j=0;j<4;j++)v[j]&=~x.v[j];}
 void unite(B x){for(int j=0;j<4;j++)v[j]|=x.v[j];}
 void meet(B x){for(int j=0;j<4;j++)v[j]&=x.v[j];}
 int intersection(B x)const{int a=0;for(int j=0;j<4;j++)a+=__builtin_popcountll(v[j]&x.v[j]);return a;}
};
K key(const int*b,int n){
 int R[8]={};
 for(int h=0;h<n;h++){
  int x=b[h];
  while(x){int i=__builtin_ctz(x);
   if(R[i])x^=R[i];else{
    for(int j=i+1;j<8;j++)if((x>>j&1)&&R[j])x^=R[j];
    for(int j=0;j<i;j++)if(R[j]>>i&1)R[j]^=x;
    R[i]=x;break;
   }
  }
 }
 K q=0;for(int a=0;a<8;a++)q|=K(R[a])<<(8*a);
 return q;
}
int binaryrank(K z){int r=0;for(int j=0;j<8;j++)r+=((z>>(8*j))&255)!=0;return r;}
vector<vector<int>> sub[8][8];
void buildsub(){
 for(int d=1;d<=7;d++)for(int k=1;k<=d;k++)
 for(int p=0;p<(1<<d);p++)if(__builtin_popcount(p)==k){
  vector<pair<int,int>> S;vector<int>b(k);int r=0;
  for(int j=0;j<d;j++)if(p>>j&1){b[r]=1<<j;for(int i=j+1;i<d;i++)if(!(p>>i&1))S.emplace_back(r,i);r++;}
  for(int z=0;z<(1<<S.size());z++){
   if(z){auto [i,j]=S[__builtin_ctz(z)];b[i]^=1<<j;}
   sub[d][k].push_back(b);
  }
 }
}
int orthogonal(int d,const vector<int>&b,int*out){
 vector<int>R;
 for(int u=1;u<256;u++){
  bool ok=true;for(int v:b)if(__builtin_parity(u&v)){ok=false;break;}
  if(ok)R.push_back(u);
 }
 K Q=key(R.data(),R.size());
 int s=0;for(int j=0;j<8;j++)if(int x=(Q>>(8*j))&255)out[s++]=x;
 assert(s==8-d);return s;
}
unordered_map<K,B> bad[6];
B bad1[256],bad2[256][256];
int chosen[16],need=16,maxfan=5;
uint64_t nodes[17]={},limit=0;
vector<pair<B,int>> all;
vector<int> sRank;
B active[256];
int rootId=0;
void prep(const string&dir){
 for(int d=3;d<=7;d++){
  int n=0;
  string name=d==3?"/cap_axis0_d":"/recursive_axis0_d";
  ifstream f(dir+name+to_string(d)+".txt");
  int c;vector<int>b(d);
  while(f>>c){
   for(int&i:b)f>>i;
   assert(f.good());
   int V[8]={},F[32]={};int k=orthogonal(d,b,V);
   B W;for(int z=1;z<(1<<k);z++){int i=z&-z;F[z]=F[z^i]^V[__builtin_ctz(i)];W.add(F[z]);}
   all.push_back({W,c});n++;
   if(c==1){for(int i=1;i<(1<<k);i++)bad1[F[i]].unite(W);continue;}
   if(c==2){for(int i=1;i<(1<<k);i++)for(int j=1;j<(1<<k);j++)if(i!=j)bad2[F[i]][F[j]].unite(W);continue;}
   if(c>maxfan || c>5)continue;
   for(int l=(32-__builtin_clz(c));l<=min(c,k);l++){
    for(auto&S:sub[k][l]){
     int q[5];for(int j=0;j<l;j++)q[j]=F[S[j]];
     bad[c][key(q,l)].unite(W);
    }
   }
  }
  assert(n>0);
 }
 cerr<<"prep capacities="<<all.size()<<" map "<<bad[3].size()<<" "<<bad[4].size()<<" "<<bad[5].size()<<endl;
}
bool verify(int len){
 B X;for(int i=0;i<len;i++)X.add(chosen[i]);
 for(auto [b,c]:all)if(X.intersection(b)>c)return false;
 for(int x=1;x<256;x++){
  int u=0;for(int j=0;j<len;j++)u+=__builtin_parity(x&chosen[j]);
  if(u<sRank[x]+len-16)return false;
 }
 return binaryrank(key(chosen,len))==8;
}
K extended(K z,int x){
 if(!z)return K(x)<<(8*__builtin_ctz(x));
 while(x){
  int i=__builtin_ctz(x), y=(z>>(8*i))&255;
  if(y){x^=y;continue;}
  for(int j=i+1;j<8;j++)if(x>>j&1)x^=(z>>(8*j))&255;
  for(int j=0;j<i;j++)if(z>>(8*j+i)&1)z^=K(x)<<(8*j);
  return z|(K(x)<<(8*i));
 }
 return z;
}
struct Plan{
 array<vector<K>,6>K0;
 Plan(int d){
  for(int i=0;i<d;i++){
   for(int k=min(i+1,5);k>1;k--)
    for(K z:K0[k-1])K0[k].push_back(extended(z,chosen[i]));
   K0[1].push_back(extended(0,chosen[i]));
  }
  for(int k=2;k<6;k++)if(K0[k].size()>6){
   sort(K0[k].begin(),K0[k].end());
   K0[k].erase(unique(K0[k].begin(),K0[k].end()),K0[k].end());
  }
 }
};
void restrict(B&x,int d,int u,const Plan&P){
 x.maskout(bad1[u]);
 for(int i=0;i<d;i++)x.maskout(bad2[u][chosen[i]]);
 if(x.size()<need-d-1)return;
 for(int k=3;k<=maxfan;k++){
  for(K z:P.K0[k-1]){
   if(auto p=bad[k].find(extended(z,u));p!=bad[k].end())x.maskout(p->second);
  }
  if(x.size()<need-d-1)return;
 }
}
struct O {B w,b,c;};
unordered_map<K,O> opp[6];
void readopp(const string&dir){
 for(int d:{3,5}){
  ifstream f(dir+"/opposite_masks_d"+to_string(d)+".txt");
  vector<int>b(d);int k=8-d;
  while(f>>b[0]){
   for(int i=1;i<d;i++)f>>b[i];
   O M;for(auto&u:M.b.v)f>>u;for(auto&u:M.c.v)f>>u;
   assert(f.good());
   int V[8],F[32]={};assert(orthogonal(d,b,V)==k);
   for(int z=1;z<(1<<k);z++){int i=z&-z;F[z]=F[z^i]^V[__builtin_ctz(i)];M.w.add(F[z]);}
   assert(opp[k].emplace(key(V,k),M).second);
  }
  assert(!opp[k].empty());
 }
 cerr<<"opposite masks "<<opp[3].size()<<" "<<opp[5].size()<<endl;
}
uint64_t prunemask=0;
bool opposite(int d,const Plan&P){
 B full;for(int u=1;u<256;u++)full.add(u);
 B A[16],C[16];for(int i=0;i<d;i++)A[i]=C[i]=full;
 for(int k:{3,5})for(K z:P.K0[k]){
  auto a=opp[k].find(z);
  if(a==opp[k].end())continue;
  const O&M=a->second;
  for(int j=0;j<d;j++)if(!M.w.has(chosen[j])){
   A[j].meet(M.b);C[j].meet(M.c);
   if(!A[j].size()||!C[j].size())return false;
  }
 }
 return true;
}
uint64_t visits=0;
int dfs(B X,int d){
 ++nodes[d];++visits;
 if(d==need){
  bool okay=verify(d);
  if(okay){cerr<<"found needed partial "<<need<<" root "<<rootId;for(int j=0;j<d;j++)cerr<<" "<<chosen[j];cerr<<endl;return 1;}
  return 0;
 }
 if(limit&&visits>=limit)return 2;
 if(visits%1000000==0)cerr<<"progress "<<visits<<" depth "<<d<<" X "<<X.size()<<endl;
 if(X.size()<=40 && need==16){
  for(int x=1;x<256;x++){
   if(!sRank[x])continue;
   int u=0;for(int j=0;j<d;j++)u+=__builtin_parity(x&chosen[j]);
   if(u+X.intersection(active[x])<sRank[x])return 0;
  }
 }
 const Plan P(d);
 if(d>=5 && X.size()<=100 && !opposite(d,P)){prunemask++;return 0;}
 if(d>=3 && X.size()<=65 && need-d>=3){
  B adjacency[256];
  B U=X;
  while(U.first()>=0){
   int v=U.first();U.rem(v);B W=X;W.rem(v);restrict(W,d,v,P);
   if(W.size()<need-d-1){X.rem(v);continue;}
   adjacency[v]=W;
  }
  if(X.size()<need-d)return 0;
  vector<pair<int,int>> colors;
  U=X;int c=0;
  while(U.size()){
   ++c; B V=U;
   while(V.size()){
    int v=V.first();V.rem(v);U.rem(v);
    colors.emplace_back(v,c);
    V.maskout(adjacency[v]);
   }
  }
  for(int i=int(colors.size())-1;i>=0;i--){
   auto [u,c]=colors[i];
   if(c<need-d)return 0;
   X.rem(u);
   B Y=adjacency[u];Y.meet(X);
   if(Y.size()<need-d-1)continue;
   chosen[d]=u;
   int p=dfs(Y,d+1);
   if(p)return p;
  }
  return 0;
 }
 while(X.size()>=need-d){
  int u=X.first();X.rem(u);B Y=X;
  restrict(Y,d,u,P);
  if(Y.size()<need-d-1)continue;
  chosen[d]=u;
  int p=dfs(Y,d+1);
  if(p)return p;
 }
 return 0;
}
int main(int argc,char**argv){
 if(argc<7)return 2;
 string dir=argv[1];
 need=atoi(argv[3]);maxfan=atoi(argv[4]);limit=strtoull(argv[5],nullptr,10);rootId=atoi(argv[6]);
 if(need<4||need>16||maxfan<3||maxfan>5||!rootId)return 2;
 buildsub();
 prep(dir);
 readopp(dir);
 vector<int>S[8];ifstream t(argv[2]);
 for(auto&a:S){a.resize(8);for(int&v:a)t>>v;}
 assert(t);
 sRank.resize(256);
 for(int u=1;u<256;u++){
  vector<int>M(8,0);
  for(int j=0;j<8;j++)if(u>>j&1)for(int k=0;k<8;k++)M[k]^=S[j][k];
  sRank[u]=binaryrank(key(M.data(),8));
  for(int v=1;v<256;v++)if(__builtin_parity(u&v))active[u].add(v);
 }
 B X;for(int i=1;i<256;i++)if(i!=rootId)X.add(i);
 chosen[0]=rootId;restrict(X,0,rootId,Plan(0));
 auto start=chrono::steady_clock::now();
 int status=0;
 if(argc>=8){
  vector<int>R2(256);
  ifstream f(argv[7]);for(int&i:R2)f>>i;
  assert(f&&R2[0]==0&&R2[rootId]==rootId);
  for(int u=1;u<256;u++)if(u!=rootId&&R2[u]==u&&X.has(u)){
   B Y=X;
   for(int v=1;v<256;v++)if(R2[v]<u)Y.rem(v);
   Y.rem(u);restrict(Y,1,u,Plan(1));chosen[1]=u;
   uint64_t before=visits;
   if(Y.size()>=need-2)status=dfs(Y,2);
   cerr<<"orbit root="<<rootId<<" second="<<u<<" candidates="<<Y.size()<<" visits="<<(visits-before)<<" status "<<status<<endl;
   if(status)break;
  }
 }else status=dfs(X,1);
 double seconds=chrono::duration<double>(chrono::steady_clock::now()-start).count();
 cerr<<"root "<<rootId<<" status "<<status<<" visits "<<visits<<" time "<<seconds<<" opp_pruned "<<prunemask<<" nodes";
 for(int i=0;i<=need;i++)cerr<<" "<<i<<":"<<nodes[i];
 cerr<<endl;
 return status;
}
