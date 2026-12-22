#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
struct Cap{
 int k;
 vector<int>b;
};
int rankF(vector<int>A){
 int R[8]={};
 int n=0;
 for(int u:A)while(u){int j=__builtin_ctz(u);if(R[j])u^=R[j];else{R[j]=u;n++;break;}}
 return n;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 vector<Cap>C;
 string D=argv[2];
 for(int d:{3,4,5,6,7}){
  string name=d==3?"/cap_axis0_d":"/recursive_axis0_d";
  ifstream f(D+name+to_string(d)+".txt");
  int c;vector<int>b(d);
  int n=0;
  while(f>>c){
   for(int&i:b)f>>i;
   if(!f||rankF(b)!=d)return 2;
   C.push_back({c,b});n++;
  }
  if(n<=0)return 2;
 }
 vector<int>A[8];ifstream t(argv[1]);
 for(auto&a:A){a.resize(8);for(int&v:a)t>>v;}
 if(!t)return 2;
 for(int g=1;g<256;g++){
  vector<int>M(8,0);
  for(int j=0;j<8;j++)if(g>>j&1)for(int k=0;k<8;k++)M[k]^=A[j][k];
  C.push_back({16-rankF(M),{g}});
 }
 vector<int>S[256];vector<int> K;
 for(auto&c:C){
  int i=K.size();K.push_back(c.k);
  for(int j=1;j<256;j++){
   bool take=true;
   for(int g:c.b)if(__builtin_parity(j&g)){take=false;break;}
   if(take)S[j].push_back(i);
  }
 }
 vector<int> H(K.size(),0), bad, loc(K.size(),-1);vector<int>bestP;
 auto add=[&](int u){int k=0;for(int f:S[u]){int deficit=H[f]++-K[f];if(deficit>=0){k+=deficit*2+1;if(!deficit){loc[f]=bad.size();bad.push_back(f);}}}return k;};
 auto rem=[&](int u){int k=0;for(int f:S[u]){int deficit=--H[f]-K[f];if(deficit>=0){k+=deficit*2+1;if(!deficit){int p=loc[f];assert(p>=0);int last=bad.back();bad[p]=last;loc[last]=p;bad.pop_back();loc[f]=-1;}}}return k;};
 auto before=[&](int u){int k=0;for(int f:S[u]){int deficit=H[f]-K[f];if(deficit>=0)k+=deficit*2+1;}return k;};
 auto inside=[&](int f,int x){for(auto j:C[f].b)if(__builtin_parity(x&j))return false;return true;};
 mt19937_64 rng(2236009);
 int best=1000000000;
 const int iterations=atoi(argv[3]);
 for(int cycle=0;cycle<18;cycle++){
  vector<int>P(16);fill(H.begin(),H.end(),0);fill(loc.begin(),loc.end(),-1);bad.clear();int cur=0;
  if(cycle%4==0||bestP.empty()){for(int i=0;i<16;i++){int v;do{v=rng()%255+1;}while(find(P.begin(),P.begin()+i,v)!=P.begin()+i);P[i]=v;}}else{P=bestP;for(int i=0;i<cycle%4;i++){int v;do{v=rng()%255+1;}while(find(P.begin(),P.end(),v)!=P.end());P[rng()%16]=v;}}
  for(int v:P)cur+=add(v);
  for(int j=0;j<iterations;j++){
   if(cur<best && rankF(P)==8){
    best=cur;bestP=P;
    cout<<"cycle "<<cycle<<" iter "<<j<<" best "<<best<<" labels";
    for(int u:P)cout<<" "<<u;
    cout<<endl;
    if(!best)return 0;
   }
   if(bad.empty()){
    if(rankF(P)==8) return 0;
    for(int tr=0;tr<4;tr++){int j0=rng()%16;cur-=rem(P[j0]);P[j0]=1+rng()%255;cur+=add(P[j0]);}
   }
   int i=rng()%16;
   bool guide=!bad.empty() && (rng()%5)!=0;
   int f=guide?bad[rng()%bad.size()]:-1;
   if(guide){vector<int>I;for(int j=0;j<16;j++)if(inside(f,P[j]))I.push_back(j);i=I[rng()%I.size()];}
   int u=P[i];
   int a=rem(u),q=-1,b=100000;
   for(int tr=0;tr<10;tr++){
    int m=1+rng()%255;
    if(find(P.begin(),P.end(),m)!=P.end()||(guide&&inside(f,m)))continue;
    int z=before(m);
    if(z<b){q=m;b=z;}
   }
   if(q<0){add(u);continue;}
   double temp=(cycle%4)?max(0.5,9.0*exp(-4.0*j/iterations)):max(0.5,15.0*exp(-5.0*j/iterations));
   if(b<=a || generate_canonical<double,53>(rng)<exp((a-b)/temp)){P[i]=q;cur+=add(q)-a;}
   else assert(add(u)==a);
  }
 }
 return 1;
}
