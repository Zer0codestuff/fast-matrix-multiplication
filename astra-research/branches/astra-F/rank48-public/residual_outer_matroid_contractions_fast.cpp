#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
using namespace std;
using Key=tuple<int,int,int>;
struct Mode{
 int n,m,k,s,d;array<array<int,3>,10>E;
 array<int,256>rank{};map<Key,long long>groups;
 int mr(array<int,8>X){array<int,8>B{};int r=0;for(int u:X)while(u){int i=31-__builtin_clz(u);if(B[i])u^=B[i];else{B[i]=u;++r;break;}}return r;}
 void record(const vector<int>&L){
  int t=0;for(int v:L)t|=v;
  int B=0;for(int i=0;i<s;i++)if(t&E[i][m])B|=1<<i;
  int lb=L.size();if(!L.empty()){
   array<int,256>V{};int n=1,sum=0,high=0;
   for(int a:L){for(int i=0;i<n;i++){int x=V[i]^a;V[n+i]=x;sum+=rank[x];high=max(high,rank[x]);}n*=2;}
   int denom=n/2;lb=max(lb,max(high,(sum+denom-1)/denom));
  }
  groups[{d-int(L.size()),B,lb}]++;
 }
 void produce(const vector<pair<int,int>>&F,size_t i,vector<int>&L){
  if(i==F.size()){record(L);return;}
  auto[a,b]=F[i];produce(F,i+1,L);L[a]^=1<<b;produce(F,i+1,L);L[a]^=1<<b;
 }
 void go(){
  for(int q=1;q<(1<<d);q++){
   array<int,8>X{};for(int i=0;i<s;i++)if(__builtin_parity(unsigned(E[i][m]&q)))X[__builtin_ctz(E[i][(m+1)%3])]^=E[i][(m+2)%3];
   rank[q]=mr(X);
  }
  for(int P=0;P<(1<<d);P++){
   vector<int>L;vector<pair<int,int>>F;for(int i=0;i<d;i++)if(P>>i&1){
    int a=L.size();L.push_back(1<<i);for(int j=i+1;j<d;j++)if(!(P>>j&1))F.emplace_back(a,j);
   }
   produce(F,0,L);
  }
 }
};
int main(){
 int tag,s,cap;array<int,3>D;array<array<int,3>,10>E;
 while(cin>>tag>>s>>cap>>D[0]>>D[1]>>D[2]){
  assert(s<=10);for(int i=0;i<s;i++)for(auto& x:E[i])cin>>x;
  array<Mode,3>M;
  array<long long,3>N{};
  for(int i=0;i<3;i++){M[i].m=i;M[i].d=D[i];M[i].s=s;M[i].E=E;M[i].go();for(auto &[k,c]:M[i].groups)N[i]+=c;}
  cout<<"orbit "<<tag<<" s "<<s<<" cap "<<cap<<" groups "<<M[0].groups.size()<<","<<M[1].groups.size()<<","<<M[2].groups.size()<<" actual policies "<<N[0]*N[1]*N[2]<<"\n";
  long long bad=0;
  for(auto [k0,v0]:M[0].groups)for(auto [k1,v1]:M[1].groups)for(auto [k2,v2]:M[2].groups){
   auto [d0,p0,l0]=k0;auto [d1,p1,l1]=k1;auto [d2,p2,l2]=k2;
   if(d0+d1+d2+__builtin_popcount(static_cast<unsigned>(p0|p1|p2))+max({l0,l1,l2})>=cap)continue;
   auto n=v0*v1*v2;bad+=n;
   cout<<"left "<<tag<<" "<<d0<<","<<p0<<","<<l0<<" "<<d1<<","<<p1<<","<<l1<<" "<<d2<<","<<p2<<","<<l2<<" count "<<n<<"\n";
  }
  cout<<"summary "<<tag<<" left "<<bad<<"\n";cout.flush();
 }
}
