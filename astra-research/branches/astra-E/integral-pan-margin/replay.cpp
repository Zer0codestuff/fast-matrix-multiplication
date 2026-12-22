#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using K=uint64_t;
struct X{int i;int s;};
int main(int argc,char**argv){
 int buckets=argc>1?atoi(argv[1]):1, shard=argc>2?atoi(argv[2]):0;
 assert(1<=buckets && 0<=shard && shard<buckets);
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string h;array<int,3>d;int r;
 cin>>h>>d[0]>>d[1]>>d[2]>>r;assert(h=="FMMQ1");
 array<int,3> shape={d[0]*d[1],d[1]*d[2],d[2]*d[0]};
 unordered_map<K,int> Q;Q.reserve(size_t(d[0])*d[1]*d[2]*5);
 auto key=[&](int a,int b,int c){return (K(a)*shape[1]+b)*shape[2]+c;};
 array<vector<X>,3>v;array<uint64_t,3> nnz={};
 uint64_t visits=0;size_t peak=0;
 for(int row=0;row<r;row++){
  int s,t;cin>>s>>t;assert(t==1&&abs(s)==1);
  for(int j=0;j<3;j++){
   int n;cin>>n;assert(n>0&&n<=shape[j]);v[j].resize(n);nnz[j]+=n;int last=-1;
   for(auto &x:v[j]){cin>>x.i>>x.s;assert(x.i>last&&x.i<shape[j]&&abs(x.s)==1);last=x.i;}
  }
  v[0].erase(remove_if(v[0].begin(),v[0].end(),[&](X x){return x.i%buckets!=shard;}),v[0].end());
  for(const auto &[i,x]:v[0])for(const auto &[j,y]:v[1])for(const auto &[k,z]:v[2]){
   auto w=key(i,j,k);auto[it,fresh]=Q.try_emplace(w,0);
   it->second+=s*x*y*z;
   if(it->second==0)Q.erase(it);
  }
  visits+=K(v[0].size())*v[1].size()*v[2].size();
  peak=max(peak,Q.size());
 }
 assert(cin>>ws);assert(cin.eof());
 for(int i=0;i<d[0];i++)for(int j=0;j<d[1];j++)for(int k=0;k<d[2];k++){
  if((i*d[1]+j)%buckets!=shard)continue;
  auto t=key(i*d[1]+j,j*d[2]+k,k*d[0]+i);
  auto it=Q.find(t);
  if(it==Q.end()||it->second!=1){cerr<<"wrong target "<<i<<","<<j<<","<<k<<"\n";return 1;}
  Q.erase(it);
 }
 uint64_t wrong=Q.size();
 cout<<"{\"shape\":["<<d[0]<<","<<d[1]<<","<<d[2]<<"],\"products\":"<<r
     <<",\"ordered_coefficient_positions\":"<<K(shape[0])*shape[1]*shape[2]
     <<",\"shard\":["<<shard<<","<<buckets<<"]"
     <<",\"signed_expansion_visits\":"<<visits<<",\"max_live_coefficients\":"<<peak
     <<",\"nnz_by_leg\":["<<nnz[0]<<","<<nnz[1]<<","<<nnz[2]
     <<"],\"unexpected\":"<<wrong<<"}\n";
 return wrong?1:0;
}
