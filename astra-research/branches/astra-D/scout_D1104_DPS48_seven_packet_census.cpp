#include <array>
#include <cassert>
#include <vector>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <cstdint>
#include <numeric>
using namespace std;
using K=uint64_t;
int C[49][8];
vector<unsigned char> flag[7];
int id(K m){
 int z=0,j=1;
 for(;m;m&=m-1)z+=C[__builtin_ctzll(m)][j++];
 return z;
}
int fld(int d,K m){return d<=2?0:flag[d][id(m)];}
vector<pair<K,int>> difficult[7];
vector<array<int,3>> type[5];
int anc[7];
uint64_t checked[8]={};
uint64_t bad[8]={};
void emit(K m,int d,const array<int,3>& S,const vector<int>& occ){
 ++bad[d];if(bad[d]<=100) {
   cout<<"unresolved "<<d<<" "<<m<<" "<<S[0]<<","<<S[1]<<","<<S[2]<<" ";
   for(int x:occ)cout<<x<<" ";cout<<endl;
 }
}
auto weighted(K m,vector<int> N,const vector<array<int,3>>& W){
 int d=N.size();
 vector<int> h;
 for(K b=m;b;b&=b-1)h.push_back(__builtin_ctzll(b));
 assert((int)h.size()==d);
 array<int,3> hi{};
 for(int u=1;u<(1<<d);u++){
   K q=0;array<int,3> t{};
   for(int j=0;j<d;j++)if(u>>j&1){q|=K(1)<<h[j];for(int a=0;a<3;a++)t[a]+=W[j][a];}
   int f=__builtin_popcount(u)==7?7:fld(__builtin_popcount(u),q);
   for(int a=0;a<3;a++)if(!(f>>a&1))hi[a]=max(hi[a],t[a]);
 }
 return hi;
}
void n5(K m){
 vector<int> occ(5,1);
 vector<array<int,3>> w(5,{1,1,1});
 for(int j=0;j<5;j++){
   occ[j]=3;
   for(auto z:type[3]){
    w[j]=z;auto h=weighted(m,occ,w);++checked[5];
    if(h[0]+h[1]+h[2]<16)emit(m,5,h,occ);
   }
   occ[j]=1;w[j]={1,1,1};
   occ[j]=2;w[j]={2,2,2};
   for(int k=j+1;k<5;k++){
    occ[k]=2;w[k]={2,2,2};
    auto h=weighted(m,occ,w);++checked[5];
    if(h[0]+h[1]+h[2]<16)emit(m,5,h,occ);
    occ[k]=1;w[k]={1,1,1};
   }
   occ[j]=1;w[j]={1,1,1};
 }
}
void n6(K m){
 vector<int> occ(6,1);
 vector<array<int,3>> w(6,{1,1,1});
 for(int j=0;j<6;j++){
   occ[j]=2;w[j]={2,2,2};
   auto h=weighted(m,occ,w);++checked[6];
   if(h[0]+h[1]+h[2]<16)emit(m,6,h,occ);
   occ[j]=1;w[j]={1,1,1};
 }
}
void n7(){
 K m=0;for(int j=0;j<7;j++)m|=K(1)<<anc[j];
 int H[8]={},L[8]={},m6=0;
 for(int u=0;u<7;u++)H[u+1]=H[u]+C[anc[u]][u+1];
 for(int u=6;u>=0;u--)L[u]=L[u+1]+(u?C[anc[u]][u]:0);
 for(int u=0;u<7;u++){m6|=7^flag[6][H[u]+L[u+1]];if(m6==7){++checked[7];return;}}
 int m5=m6;
 for(int u=0;u<7;u++)for(int v=u+1;v<7;v++){
   K q=m^(K(1)<<anc[u])^(K(1)<<anc[v]);
   m5|=7^fld(5,q);
   if(m5==7&&m6){++checked[7];return;}
 }
 auto hi=weighted(m,vector<int>(7,1),vector<array<int,3>>(7,{1,1,1}));
 ++checked[7];
 if(hi[0]+hi[1]+hi[2]<16)emit(m,7,hi,vector<int>(7,1));
}
void rec(int i,int p){
 if(i==7){n7();return;}
 for(int j=p;j<=48-(7-i);j++){anc[i]=j;rec(i+1,j+1);}
}
int main(int argc,char**argv){
 for(int i=0;i<49;i++)for(int j=0;j<8;j++)C[i][j]=(j==0?1:(i==0?0:C[i-1][j]+C[i-1][j-1]));
 for(int i=3;i<=6;i++)flag[i].resize(C[48][i],0);
 int a,d;K m;
 ifstream in(argv[1]);
 assert(in);
 while(in>>a>>d>>m){assert(d>=3&&d<=6&&__builtin_popcountll(m)==d);flag[d][id(m)]|=1<<a;}
 ifstream S(argv[2]);
 assert(S);
 array<int,3> z;
 while(S>>d>>z[0]>>z[1]>>z[2])type[d].push_back(z);
 assert(!type[3].empty());
 // Canonical subsets, enumerate all already-defective five/six leaves only.
 // Cases with >=2 full direct modes have simple in-text estimates.
 for(d=5;d<=6;d++){
   K all=(K(1)<<48)-1;
   for(m=(K(1)<<d)-1;m<=all;){
    if(__builtin_popcount(fld(d,m))>=2){if(d==5)n5(m);else n6(m);}
    K u=m&-m,v=m+u;m=v+(((m^v)/u)>>2);
   }
 }
 rec(0,0);
 for(int j=5;j<=7;j++)cerr<<j<<" checked "<<checked[j]<<" unresolved "<<bad[j]<<endl;
}
