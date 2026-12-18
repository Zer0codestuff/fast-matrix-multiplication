#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <climits>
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
array<array<S,2>,256>allowed;
bool filter_tight=false;
long long zero_rejects=0;
int maxk;
long long dfs_visits=0,dfs_cap=LLONG_MAX;
bool stopped=false;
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
bool subspace_ok(const array<int,16>&X){
 array<array<S,2>,16>F;
 for(auto &r:F)for(auto &u:r){for(int i=1;i<256;i++)u.put(i);}
 for(int j=0;j<255;j++){
  const Row&r=R[j];int n=0;
  for(int x:X)n+=A[x][j];
  if(n!=r.k)continue;
  for(int i=0;i<16;i++)if(A[X[i]][j])for(int m=0;m<2;m++){
   F[i][m].andit(allowed[r.m][m]);
   if(!(F[i][m].x[0]|F[i][m].x[1]|F[i][m].x[2]|F[i][m].x[3]))return false;
  }
 }
 return true;
}
void final(const vector<int>&F,const vector<int>&N){
 assert(F.size()+N.size()==16);
 array<int,16>X{};copy(F.begin(),F.end(),X.begin());copy(N.begin(),N.end(),X.begin()+F.size());
 if(!special(X))return;
 if(filter_tight&&!subspace_ok(X)){zero_rejects++;return;}
 sort(X.begin(),X.end());
 if(seen.insert(X).second){
  cout<<"candidate";for(int a:X)cout<<" "<<a;
  cout<<"\n";
 }
}
void fillnew(const vector<int>&F,vector<int>&N,const vector<pair<int,int>>&K,int left,int remainA,int lim){
 if(stopped||seen.size()>=size_t(lim))return;
 if(++dfs_visits>dfs_cap){stopped=true;return;}
 if(!left){final(F,N);return;}
 int act=(left==remainA);
 S S0=Ac[act];
 if(!N.empty()&&w(N.back(),light)==act){for(int i=1;i<N.back();i++)S0.erase(i);}
 for(auto [i,d]:K){
  if(d>left)return;
  if(R[i].inactive && d>left-remainA)return;
  if(d==left || (R[i].inactive && !act && d==left-remainA))S0.andit(R[i].ok);
 }
 for(int j=0;j<4;j++){
  u B0=S0.x[j];
  while(B0){
   int q=64*j+__builtin_ctzll(B0);B0&=B0-1;
   vector<pair<int,int>>K0;bool bad=false;
   for(auto [i,r]:K){
    r-=A[q][i];
    if(r>left-1 || (R[i].inactive && r>left-1-remainA+act)){bad=true;break;}
    if(r>0)K0.emplace_back(i,r);
   }
   if(bad)continue;
   N.push_back(q);fillnew(F,N,K0,left-1,remainA-act,lim);N.pop_back();
  }
 }
}
void search(const array<int,17>&X,int k,const vector<int>&V,const array<int,400>&sum0,int lim){
 if(stopped||seen.size()>=size_t(lim))return;
 if(int(V.size())<k){
  for(int j=V.empty()?0:V.back()+1;j<17;j++){
   auto W=V;W.push_back(j);search(X,k,W,sum0,lim);
  }
  return;
 }
 int needActive=0,d=k-1;
 for(int i:V)needActive+=w(light,X[i]);
 if(needActive>d)return;
 vector<pair<int,int>>K;
 for(unsigned j=0;j<R.size();j++){
  int n=sum0[j];for(int i:V)n-=A[X[i]][j];
  int t=R[j].k-n;
  if(t>0){if(t>d || (R[j].inactive&&(t>d-needActive)))return;K.emplace_back(j,t);}
 }
 vector<int>F,N;
 for(int j=0;j<17;j++)if(find(V.begin(),V.end(),j)==V.end())F.push_back(X[j]);
 fillnew(F,N,K,d,needActive,lim);
}
S span8(const array<int,8>&X){
 S Q;Q.put(0);
 array<int,256>M{};
 for(int u=1;u<256;u++){int i=__builtin_ctz(u);M[u]=M[u^(1<<i)]^X[i];Q.put(M[u]);}
 return Q;
}
int main(int argc,char**argv){
 int k=argc>1?stoi(argv[1]):3,lim=argc>2?stoi(argv[2]):20000;assert(k<=7);maxk=k;filter_tight=(argc>3&&stoi(argv[3]));if(argc>4)dfs_cap=stoll(argv[4]);
 int n,m;cin>>light>>n;
 for(int j=0;j<n;j++){Row r;cin>>r.m>>r.k>>m;r.inactive=m;R.push_back(r);}
 for(auto & p:P)for(int &x:p)cin>>x;
 if(filter_tight)for(int k=1;k<256;k++){
  array<int,8>A0{},B0{};
  for(int &x:A0)cin>>x;
  for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(A0[i]>>j&1)B0[j]|=1<<i;
  allowed[k][0]=span8(B0);allowed[k][1]=span8(A0);
 }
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
  if(stopped||seen.size()>=size_t(lim))break;
  cout<<"checked seed "<<seen0<<" current zero-tight "<<zero_rejects<<" viable "<<seen.size()<<" visits "<<dfs_visits<<"\n";cout.flush();
 }
 cout<<"light "<<light<<" seed C codes "<<seen0<<" rejected zero-tight-factor "<<zero_rejects<<" constrained candidates "<<seen.size()<<" complete "<<(!stopped && seen.size()<size_t(lim))<<" visits "<<dfs_visits<<"\n";
}
