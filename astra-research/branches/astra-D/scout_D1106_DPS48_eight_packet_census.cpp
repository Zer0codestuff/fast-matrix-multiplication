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
int anc[8];
uint64_t checked[9]={};
uint64_t bad[9]={};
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
   int f=__builtin_popcount(u)>=7?7:fld(__builtin_popcount(u),q);
   for(int a=0;a<3;a++)if(!(f>>a&1))hi[a]=max(hi[a],t[a]);
 }
 return hi;
}
void nh(K m,int d){
 vector<int> occ(d,1);
 vector<array<int,3>> W(d,{1,1,1});
 int badm=fld(d,m);
 auto act=[&](){
   auto h=weighted(m,occ,W);++checked[d];
   if(h[0]+h[1]+h[2]<18)emit(m,d,h,occ);
 };
 // If at least two modes are certified fully direct, the in-text simple
 // lower bounds apply to every supported occupancy/profile on d>=5.
 if(__builtin_popcount(badm)<2)return;
 auto rec=[&](auto&self,int i,int left)->void{
   if(!left){act();return;}
   if(i==d)return;
   self(self,i+1,left);
   for(int k=1;k<=min(left,3);k++){
     occ[i]=1+k;
     for(auto w:type[k+1]){W[i]=w;self(self,i+1,left-k);}
     occ[i]=1;W[i]={1,1,1};
   }
 };
 rec(rec,0,8-d);
}
int roots8;
int f6all(K m,int i,int j,int end){
  // colex index with omitted leaves at positions i,j.
  int z=0,k=1;
  for(int q=0;q<end;q++)if(q!=i&&q!=j)z+=C[anc[q]][k++];
  return flag[6][z];
}
void n7(){
 K m=0;for(int j=0;j<7;j++)m|=K(1)<<anc[j];
 int H[8]={},L[8]={},ma=0;
 for(int u=0;u<7;u++)H[u+1]=H[u]+C[anc[u]][u+1];
 for(int u=6;u>=0;u--)L[u]=L[u+1]+(u?C[anc[u]][u]:0);
 array<int,7> D;
 for(int u=0;u<7;u++){D[u]=7^flag[6][H[u]+L[u+1]];ma|=D[u];}
 if(ma==7){checked[7]+=7;return;}
 vector<int>N(7,1);
 vector<array<int,3>>w(7,{1,1,1});
 for(int j=0;j<7;j++){
   N[j]=2;w[j]={2,2,2};
   auto h=weighted(m,N,w);++checked[7];
   if(h[0]+h[1]+h[2]<18)emit(m,7,h,N);
   N[j]=1;w[j]={1,1,1};
 }
}
void n8(){
 K m=0;for(int q=0;q<8;q++)m|=K(1)<<anc[q];
 int ma=0;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
   ma|=7^f6all(m,i,j,8);
   if(ma==7){++checked[8];return;}
 }
 // Here at least one mode cannot certify six; get possible extra
 // rank from explicitly tested seven/eight actual physical supports.
 ++checked[8]; ++bad[8];if(bad[8]<=400000)cout<<"unresolved 8 "<<m<<" "<<ma<<char(10);
}
void rec(int i,int p){
 if(i==roots8){if(roots8==8)n8();else n7();return;}
 for(int j=p;j<=48-(roots8-i);j++){anc[i]=j;rec(i+1,j+1);}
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
    nh(m,d);
    K u=m&-m,v=m+u;m=v+(((m^v)/u)>>2);
   }
 }
 for(roots8=7;roots8<=8;roots8++)rec(0,0);
 for(int j=5;j<=8;j++)cerr<<j<<" checked "<<checked[j]<<" unresolved "<<bad[j]<<endl;
}
