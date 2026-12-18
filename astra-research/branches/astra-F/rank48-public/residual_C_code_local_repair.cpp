#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using u=uint64_t;
struct S{array<u,4>x{};void erase(u k){x[k/64]&=~(1ull<<(k%64));}void put(u k){x[k/64]|=1ull<<(k%64);}
 S operator&(const S&B)const{S R;for(int j=0;j<4;j++)R.x[j]=x[j]&B.x[j];return R;}void andit(const S&B){for(int j=0;j<4;j++)x[j]&=B.x[j];}
};
struct Row{int m,k;bool inactive;S ok;};
vector<Row>R;int light;array<array<int,3>,3>P{};S Ac[2];array<array<unsigned char,400>,256>A{};
set<array<int,16>>seen;
int w(int a,int b){return __builtin_parity(unsigned(a&b));}
long long visits=0;
bool special(const array<int,16>&X){
 int n=0;
 for(int u:X)n+=w(u,P[0][0])||w(u,P[1][0]);
 if(n<7)return false;
 for(auto q:P){
  int m=0,e=0;for(int x:X){m+=w(q[0],x);e+=x==q[1]||x==q[2];}
  if(m<4||2*m+e<12)return false;
 }
 return true;
}
void final(const vector<int>&F,const vector<int>&N){
 assert(F.size()+N.size()==16);
 array<int,16>X{};copy(F.begin(),F.end(),X.begin());copy(N.begin(),N.end(),X.begin()+F.size());
 if(!special(X))return;
 sort(X.begin(),X.end());
 if(seen.insert(X).second){
  cout<<"candidate";for(int a:X)cout<<" "<<a;
  cout<<"\n";
 }
}
void search(const array<int,17>&X,int k,const vector<int>&V,const array<int,400>&sum0,int lim){
 if(seen.size()>=size_t(lim))return;
 if(int(V.size())<k){
  for(int j=V.empty()?0:V.back()+1;j<17;j++){
   auto W=V;W.push_back(j);search(X,k,W,sum0,lim);
  }
  return;
 }
 int needActive=0,d=k-1;array<int,400>L{};
 for(int i:V)needActive+=w(light,X[i]);
 if(needActive>d)return;
 S t0=Ac[needActive!=0];
 S t1=Ac[needActive==d];
 vector<int>N;
 for(unsigned j=0;j<R.size();j++){
  int n=sum0[j];for(int i:V)n-=A[X[i]][j];
  int t=R[j].k-n;
  if(t>0){
   if(t>d)return;
   if(d==t){t0.andit(R[j].ok);t1.andit(R[j].ok);}
   else N.push_back(j);
  }
 }
 vector<int>F;
 for(int j=0;j<17;j++)if(find(V.begin(),V.end(),j)==V.end())F.push_back(X[j]);
 if(!d){final(F,{});return;}
 for(int j=0;j<4;j++){
  u S0=t0.x[j];
  while(S0){int c=64*j+__builtin_ctzll(S0);S0&=S0-1;
   if(d==1){final(F,{c});continue;}
   S S1=t1;
   for(int i:N)if(!A[c][i])S1.andit(R[i].ok);
   for(int m=0;m<4;m++){
    u W=S1.x[m];
    while(W){
     int q=64*m+__builtin_ctzll(W);W&=W-1;
     if(needActive%2==0 && q<c)continue;
     final(F,{c,q});
    }
   }
  }
 }
}
int main(int argc,char**argv){
 int k=argc>1?stoi(argv[1]):3,lim=argc>2?stoi(argv[2]):20000;assert(k<=3);
 int n,m;cin>>light>>n;
 for(int j=0;j<n;j++){Row r;cin>>r.m>>r.k>>m;r.inactive=m;R.push_back(r);}
 for(auto & p:P)for(int &x:p)cin>>x;
 for(int x=1;x<256;x++){
  Ac[w(x,light)].put(x);
  for(unsigned j=0;j<R.size();j++){
   bool v=w(x,R[j].m)&&(!R[j].inactive||!w(x,light));
   A[x][j]=v;if(v)R[j].ok.put(x);
  }
 }
 unsigned seen0=0;
 array<int,17>X;
 while(cin>>X[0]){
  for(int j=1;j<17;j++)cin>>X[j];
  int s=0;for(int x:X)s+=w(x,light);assert(s==8);
  array<int,400>L{};for(int x:X)for(unsigned j=0;j<R.size();j++)L[j]+=A[x][j];
  for(int d=1;d<=k;d++)search(X,d,{},L,lim);
  ++seen0;
  if(seen.size()>=size_t(lim))break;
 }
 cout<<"light "<<light<<" seed C codes "<<seen0<<" constrained candidates "<<seen.size()<<"\n";
}
