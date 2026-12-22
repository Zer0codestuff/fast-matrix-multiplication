#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t;
struct Scout {
 int m,d;U diag;
 vector<int> pre;
 mt19937_64 g{202612291};
 int rank(U x) const {
  if(!pre.empty())return pre[x];
  unsigned G[9]={};int r=0;
  unsigned mask=(1u<<m)-1;
  for(int j=0;j<m;j++) {unsigned v=x&mask;x>>=m;
   while(v){int b=31-__builtin_clz(v);if(G[b])v^=G[b];else{G[b]=v;++r;break;}}
  }return r;
 }
 explicit Scout(int _m):m(_m) {
  diag=0; for(int j=0;j<m;j++)diag|=U(1)<<(m*j+j);
  if(m<=4) {
   vector<int> arr(1<<(m*m));
   for(size_t x=0;x<arr.size();x++)arr[x]=rank(x);
   pre.swap(arr);
  }
 }
 vector<U> span(const vector<U>& A) const {
  vector<U> E{0};
  for(U a:A) {int n=E.size();for(int j=0;j<n;j++){U v=a^E[j];if(v==0)return {};E.push_back(v);}}
  return E;
 }
 int val(const vector<U>& A) const {
  auto E=span(A);if(E.empty())return 1000000000;
  int S=0;for(U x:E)S+=1<<rank(x^diag);
  return S;
 }
 void print(const vector<U>& A,int d,int S) const {
  vector<int> H(m+1,0);for(U x:span(A))H[rank(x^diag)]++;
  cout<<"m "<<m<<" d "<<d<<" sum "<<S<<" ave "<<setprecision(9)<<double(S)/double(1u<<(m+d))
      <<" diagbase "<<pow(.75,m)<<" threshold "<<-.5*log2(double(S)/double(1u<<(m+d)))/m<<" : ";
  for(U x:A)cout<<x<<" ";cout<<" hist ";for(int x:H)cout<<x<<" ";cout<<"\n";
 }
 void exhaustive3() const {
   vector<U> best; int S=1<<20;
   for(U x=1;x<512;x++)for(U y=x+1;y<512;y++) {
    U xy=x^y;if(xy<y)continue;
    int fixed=8+(1<<rank(diag^x))+(1<<rank(diag^y))+(1<<rank(diag^xy));
    for(U z=xy+1;z<512;z++)if((z^x)>z && (z^y)>z && (z^xy)>z) {
     int w=fixed+(1<<rank(diag^z))+(1<<rank(diag^z^x))+(1<<rank(diag^z^y))+(1<<rank(diag^z^xy));
     if(w<S){best={x,y,z};S=w;}
    }
   }print(best,3,S);
 }
 void anneal(int d,int n,int runs) {
   U mask=(m==8)?~0ULL:((1ULL<<(m*m))-1);int best=100000000;vector<U>B;
   for(int run=0;run<runs;run++) {
    vector<U>A(d);
    if(run%2==0){
      for(int j=0;j<min(d,m);j++)A[j]=1ULL<<(m*j+j);
      for(int j=m;j<d;j++)A[j]=g()&mask;
    }else for(U&x:A)x=g()&mask;
    int S=val(A);
    for(int k=0;k<n;k++){
      int j=g()%d;U old=A[j];
      if(g()%12==0)A[j]^=(g()&mask);
      else A[j]^=(1ULL<<(g()%(m*m)));
      int T=val(A);
      double temp=double(1u<<(m+d))*0.013*(1.0-double(k)/n)+0.01;
      if(T<=S|| (T<100000000 && (double(g()%1000000)/1e6)<exp(double(S-T)/temp)))S=T;
      else A[j]=old;
      if(S<best){best=S;B=A;}
    }
   }
   print(B,d,best);
 }
};
int main(){
 Scout S(3); S.exhaustive3();
 for(int m=3;m<=7;m++){Scout A(m);for(int d=max(2,m-2);d<=m+2;d++)A.anneal(d,6000,12);}
}
