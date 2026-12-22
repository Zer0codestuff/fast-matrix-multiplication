#include <array>
#include <cassert>
#include <vector>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <cstdint>
#include <numeric>
#include <unordered_map>
using namespace std;
using K=uint64_t;
uint64_t C[49][11];
vector<unsigned char> flag[8];
unordered_map<K,int> atom8;
int id(K m){
 int z=0,j=1;
 for(;m;m&=m-1)z+=C[__builtin_ctzll(m)][j++];
 return z;
}
int fld(int d,K m){
 if(d<=2)return 0;
 if(d<=6)return flag[d][id(m)];
 if(d==7)return 7^flag[d][id(m)];
 assert(d==8);
 int f=7;
 for(K b=m;b;b&=b-1){f&=flag[7][id(m^(b&-b))];if(!f)return 7;}
 auto it=atom8.find(m);if(it!=atom8.end())f&=~it->second;
 return 7^f;
}
vector<pair<K,int>> difficult[7];
vector<array<int,3>> type[6];
int anc[10];
uint64_t checked[11]={};
uint64_t bad[11]={};
void emit(K m,int d,const array<int,3>& S,const vector<int>& occ){
 ++bad[d];if(bad[d]<=1000000) {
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
   int f=__builtin_popcount(u)>=8?7:fld(__builtin_popcount(u),q);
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
   if(h[0]+h[1]+h[2]<22)emit(m,d,h,occ);
 };
 // At five leaves the heavy slots are already covered by D1122.
 // At six leaves the case 5+1+1+1+1+1 is included here.
 if(__builtin_popcount(badm)<2)return;
 auto rec=[&](auto&self,int i,int left)->void{
   if(!left){act();return;}
   if(i==d)return;
   self(self,i+1,left);
   for(int k=1;k<=min(left,d==5?3:4);k++){
     occ[i]=1+k;
     for(auto w:type[k+1]){W[i]=w;self(self,i+1,left-k);}
     occ[i]=1;W[i]={1,1,1};
   }
 };
 rec(rec,0,10-d);
}
int roots;
K maskn(int n){K m=0;for(int j=0;j<n;j++)m|=K(1)<<anc[j];return m;}
int cover(int d,int n,K m){
 int U=0;
 int k=n-d;
 if(!k)return 7^fld(d,m);
 if(k==1){
  for(int i=0;i<n;i++){U|=7^fld(d,m^(K(1)<<anc[i]));if(U==7)return U;}
 }else if(k==2){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
   {U|=7^fld(d,m^(K(1)<<anc[i])^(K(1)<<anc[j]));if(U==7)return U;}
 }else if(k==3){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int t=j+1;t<n;t++)
   {U|=7^fld(d,m^(K(1)<<anc[i])^(K(1)<<anc[j])^(K(1)<<anc[t]));if(U==7)return U;}
 }
 else if(k==4){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int t=j+1;t<n;t++)for(int v=t+1;v<n;v++)
   {U|=7^fld(d,m^(K(1)<<anc[i])^(K(1)<<anc[j])^(K(1)<<anc[t])^(K(1)<<anc[v]));if(U==7)return U;}
 }else assert(false);
 return U;
}
vector<K> cache8;
bool good(int n,K m){
 if(n==7){
   int X=7^fld(7,m);
   if(X==7)return true;
   if(__builtin_popcount(X)==2){
     int u=7^X;
     for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
       if(!(fld(3,(K(1)<<anc[i])|(K(1)<<anc[j])|(K(1)<<anc[k]))&u))return true;
   }
   return false;
 }
 assert(n==8||n==9||n==10);
 int X=cover(8,n,m);
 if(__builtin_popcount(X)==3)return true;
 int y=cover(7,n,m)|X;
 if(8*__builtin_popcount(X)+7*__builtin_popcount(y^X)>=22)return true;
 int Z=cover(6,n,m)|y;
 return 8*__builtin_popcount(X)+7*__builtin_popcount(y^X)+6*__builtin_popcount(Z^y)>=22;
}
void active(int n,K m){
 if(good(n,m)){++checked[n]; if(n==8){int i=id(m);cache8[i/64]|=K(1)<<(i%64);}return;}
 if(n==10){
    ++checked[10];++bad[10];
    if(bad[10]<=1000000)cout<<"unresolved 10 "<<m<<" 0,0,0 1 1 1 1 1 1 1 1 1 1"<<char(10);
    return;
 }
 int L[3][512]{};K Q[512]={};assert(n<=9);
 for(int u=1;u<(1<<n);u++){
   int v=u&-u;Q[u]=Q[u^v]^(K(1)<<anc[__builtin_ctz(v)]);
   int d=__builtin_popcount(u);if(d>8)continue;
   int t=fld(d,Q[u]);for(int a=0;a<3;a++)if(!(t>>a&1))L[a][u]=d;
 }
 for(int p=0;p<n;p++)for(int u=0;u<(1<<n);u++)if(!(u>>p&1))
    for(int a=0;a<3;a++)L[a][u]=max(L[a][u],L[a][u|(1<<p)]);
 vector<int>N(n,1);
 auto act=[&](){
   vector<array<int,3>> W(n);
   auto po=[&](auto&self,int j)->bool{
     if(j<n){for(auto v:type[N[j]]){W[j]=v;if(!self(self,j+1))return false;}return true;}
   array<int,3> R{};
   int e=0;for(int i=0;i<n;i++)if(N[i]>1)e|=1<<i;
   for(int u=e;;u=(u-1)&e){
     array<int,3>b{};for(int i=0;i<n;i++)if(u>>i&1)for(int a=0;a<3;a++)b[a]+=W[i][a]-1;
     for(int a=0;a<3;a++)if(L[a][u])R[a]=max(R[a],L[a][u]+b[a]);
     if(!u)break;
   }
   if(R[0]+R[1]+R[2]<22){
       // A profile may have triple/quadruple rank below occupancy in a mode.
       // Print it for the independent, actual-weight fallback.
       emit(m,n,R,N);return false;
   }
   return true;};
   po(po,0);++checked[n];
 };
 auto gen=[&](auto&self,int j,int left)->void{
   if(!left){act();return;}
   if(j==n)return;
   self(self,j+1,left);
   for(int k=1;k<=min(left,3);k++){N[j]=1+k;self(self,j+1,left-k);}
   N[j]=1;
 };
 gen(gen,0,10-n);
}
void rec(int i,int p){
 if(i==roots){active(i,maskn(i));return;}
 if(roots>=9 && i==8){
    int q=id(maskn(i));
    if((cache8[q/64]>>(q%64))&1){
       checked[roots]+=C[48-p][roots-i];return;
    }
 }
 if(roots==10 && i==9 && good(i,maskn(i))){
    checked[10]+=C[48-p][10-i];return;
 }
 for(int j=p;j<=48-(roots-i);j++){anc[i]=j;rec(i+1,j+1);}
}
int main(int argc,char**argv){
 for(int i=0;i<49;i++)for(int j=0;j<11;j++)
    C[i][j]=(j==0?1:(i==0?0:C[i-1][j]+C[i-1][j-1]));
 for(int i=3;i<=7;i++)flag[i].resize(C[48][i],0);
 int a,d;K m;
 ifstream in(argv[1]);
 assert(in);
 while(in>>a>>d>>m){assert(d>=3&&d<=6&&__builtin_popcountll(m)==d);flag[d][id(m)]|=1<<a;}
 ifstream S(argv[2]);
 assert(S);
 array<int,3> z;
 while(S>>d>>z[0]>>z[1]>>z[2])type[d].push_back(z);
 assert(!type[3].empty());
 ifstream f(argv[3],ios::binary);
 f.read(reinterpret_cast<char*>(flag[7].data()),flag[7].size());
 assert(f&&f.peek()==EOF);
 ifstream atom(argv[4]);assert(atom);
 while(atom>>a>>m)atom8[m]|=1<<a;
 for(d=5;d<=6;d++){
   K all=(K(1)<<48)-1;
   for(m=(K(1)<<d)-1;m<=all;){
    nh(m,d);
    K u=m&-m,v=m+u;m=v+(((m^v)/u)>>2);
   }
 }
 cache8.resize((C[48][8]+63)/64);
 for(roots=7;roots<=10;roots++){rec(0,0);cerr<<"finished n="<<roots<<" check="<<checked[roots]<<" unresolved="<<bad[roots]<<endl;}
 for(int j=5;j<=10;j++)cerr<<j<<" checked "<<checked[j]<<" unresolved "<<bad[j]<<endl;
}
