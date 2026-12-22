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
int C[49][10];
vector<unsigned char> flag[8];
int id(K m){
 int z=0,j=1;
 for(;m;m&=m-1)z+=C[__builtin_ctzll(m)][j++];
 return z;
}
int fld(int d,K m){return d<=2?0:(d==7?7^flag[d][id(m)]:flag[d][id(m)]);}
vector<pair<K,int>> difficult[7];
vector<array<int,3>> type[5];
int anc[9];
uint64_t checked[10]={};
uint64_t bad[10]={};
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
   if(h[0]+h[1]+h[2]<20)emit(m,d,h,occ);
 };
 // >=2 fully direct modes certified independently in small profile table.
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
 rec(rec,0,9-d);
}
int roots;
K maskn(int n){K m=0;for(int j=0;j<n;j++)m|=K(1)<<anc[j];return m;}
int max7(int n,K m){
 int U=0;
 if(n==7)return 7^fld(7,m);
 for(int i=0;i<n;i++)if(n==8){U|=7^fld(7,m^(K(1)<<anc[i]));if(U==7)return U;}
 else for(int j=i+1;j<n;j++){U|=7^fld(7,m^(K(1)<<anc[i])^(K(1)<<anc[j]));if(U==7)return U;}
 return U;
}
bool rem6(int n,K m,int U){
 assert(__builtin_popcount(U)==2);
 int a=7^U;
 if(n==7){
  for(int i=0;i<n;i++)if(!(fld(6,m^(K(1)<<anc[i]))&a))return true;
 }else if(n==8){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
   if(!(fld(6,m^(K(1)<<anc[i])^(K(1)<<anc[j]))&a))return true;
 }else if(n==9){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
   if(!(fld(6,m^(K(1)<<anc[i])^(K(1)<<anc[j])^(K(1)<<anc[k]))&a))return true;
 }
 return false;
}
bool good(int n,K m){
 int u=max7(n,m);
 return u==7||(__builtin_popcount(u)==2&&rem6(n,m,u));
}
void active(int n,K m){
 const int ct=n==7?49:(n==8?8:1);
 checked[n]+=ct;
 if(good(n,m))return;
 int L[3][256]{};
 assert(n<=9);
 if(n==9){
    ++bad[9];
    if(bad[9]<=1000000)cout<<"unresolved 9 "<<m<<" 0,0,0 1 1 1 1 1 1 1 1 1"<<char(10);
    return;
 }
 K C0[256]={};
 for(int s=1;s<(1<<n);s++){
   int u=s&-s;C0[s]=C0[s^u]^(K(1)<<anc[__builtin_ctz(u)]);
   int d=__builtin_popcount(s); if(d>7)continue;
   int t=fld(d,C0[s]); for(int a=0;a<3;a++)if(!(t>>a&1))L[a][s]=d;
 }
 for(int p=0;p<n;p++)for(int s=0;s<(1<<n);s++)if(!(s>>p&1))
    for(int a=0;a<3;a++)L[a][s]=max(L[a][s],L[a][s|(1<<p)]);
 auto calc=[&](int i,int j,int ri,int rj,int a){
   int m=(1<<i),n=j<0?0:1<<j;
   int r=L[a][0];
   if(L[a][m])r=max(r,L[a][m]+ri);
   if(n&&L[a][n])r=max(r,L[a][n]+rj);
   if(n&&L[a][m|n])r=max(r,L[a][m|n]+ri+rj);
   return r;
 };
 for(int i=0;i<n;i++){
   vector<int> occ(n,1);
   if(n==8){occ[i]=2;array<int,3> s;for(int a=0;a<3;a++)s[a]=calc(i,-1,1,0,a);
            if(s[0]+s[1]+s[2]<20)emit(m,n,s,occ);}
   else{
     occ[i]=3;
     for(auto T:type[3]){
       array<int,3> s;for(int a=0;a<3;a++)s[a]=calc(i,-1,T[a]-1,0,a);
       if(s[0]+s[1]+s[2]<20){emit(m,n,s,occ);break;}
     }
     occ[i]=2;
     for(int j=i+1;j<n;j++){
       occ[j]=2;array<int,3> s;for(int a=0;a<3;a++)s[a]=calc(i,j,1,1,a);
       if(s[0]+s[1]+s[2]<20)emit(m,n,s,occ);
       occ[j]=1;
     }
   }
 }
}
void rec(int i,int p){
 if(i==roots){active(i,maskn(i));return;}
 if(roots==9 && i>=7 && good(i,maskn(i))){
    checked[9]+=C[48-p][9-i];
    return;
 }
 for(int j=p;j<=48-(roots-i);j++){anc[i]=j;rec(i+1,j+1);}
}
int main(int argc,char**argv){
 for(int i=0;i<49;i++)for(int j=0;j<10;j++)if(j<=9)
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
 for(d=5;d<=6;d++){
   K all=(K(1)<<48)-1;
   for(m=(K(1)<<d)-1;m<=all;){
    nh(m,d);
    K u=m&-m,v=m+u;m=v+(((m^v)/u)>>2);
   }
 }
 for(roots=7;roots<=9;roots++)rec(0,0);
 for(int j=5;j<=9;j++)cerr<<j<<" checked "<<checked[j]<<" unresolved "<<bad[j]<<endl;
}
