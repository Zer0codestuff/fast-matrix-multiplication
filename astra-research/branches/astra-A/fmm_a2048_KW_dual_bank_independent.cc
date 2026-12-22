#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <cassert>
using namespace std;
using K=uint32_t;
using U=uint64_t;
struct E{K x;U y;int w;};
using G=map<K,map<U,int>>;
int target=0;
long long limit=0,nodes=0;
chrono::steady_clock::time_point deadline;
int depth=0;
template<typename U0,size_t n> int gf_rank(vector<U0> v){
 array<U0,n> B{};int r=0;
 for(U0 x:v)while(x){
  U y=x;int j=y?__builtin_ctzll(y):64+__builtin_ctzll(U((__uint128_t(x))>>64));
  if(!B[j]){B[j]=x;++r;break;}x^=B[j];
 }
 return r;
}
int cost(const G&G0,const vector<K>&forget){
 vector<E> L;int tot=0,wmax=0,base=0;
 for(auto &[x,Q]:G0)if(find(forget.begin(),forget.end(),x)==forget.end()){
  int k=0;
  for(auto [y,w]:Q){k=max(k,w);tot+=w;wmax=max(wmax,w);L.push_back({x,y,w});}
  base+=k;
 }
 int cut=0;
 for(int k=1;k<=wmax;k++){
  vector<U>A;vector<__uint128_t>B;
  for(auto p:L)if(p.w>=k){A.push_back(p.x);B.push_back((__uint128_t(p.y)<<32)|p.x);}
  cut+=gf_rank<__uint128_t,96>(B)-gf_rank<U,32>(A);
 }
 return min(base,tot-cut);
}
int recurse(G A, int got){
 if(A.count(0)){
  auto &z=A[0];auto i=z.find(0);if(i!=z.end())got+=i->second;
  A.erase(0);
 }
 if(got>=target)return 2;
 if(++nodes>limit||(nodes%1024==0&&chrono::steady_clock::now()>deadline))return 1;
 int gain=0;
 for(auto &[x,v]:A){auto f=v.find(0);if(f!=v.end())gain+=f->second;}
 if(gain+got>=target)return 2;
 if(got+cost(A,{})<target)return 0;
 // Implement equivalent prediction for triples using map joins instead
 // of the other solver's three explicit nested factor loops.
 map<K,int> importance,cap;
 for(auto &[x,v]:A){int w=0;for(auto [y,m]:v)w=max(w,m);cap[x]=w;}
 vector<tuple<int,K,K,K,int>>cuts;
 for(auto i=A.begin();i!=A.end();++i)for(auto j=next(i);j!=A.end();++j){
  auto k=A.find(i->first^j->first);if(k==A.end()||k->first<=j->first)continue;
  K x=i->first,y=j->first,z=k->first;int raw=cap[x]+cap[y]+cap[z];
  int bound=raw-min({cap[x],cap[y],cap[z]});
  for(auto [a,v]:i->second)for(auto [b,w]:j->second){
   auto l=k->second.find(a^b);
   if(l!=k->second.end())bound=max(bound,v+w+l->second);
  }
  int e=raw-bound;importance[x]+=e+2;importance[y]+=e+2;importance[z]+=e+2;
  if(e)cuts.push_back({e,x,y,z,bound});
 }
 sort(cuts.rbegin(),cuts.rend());
 vector<K> used;
 int sum=0;
 for(auto [s,a,b,c,k]:cuts)
  if(find(used.begin(),used.end(),a)==used.end()&&find(used.begin(),used.end(),b)==used.end()&&find(used.begin(),used.end(),c)==used.end()){
   used.insert(used.end(),{a,b,c});sum+=k;
  }
 if(got+sum+cost(A,used)<target)return 0;
 K x=0;int best=-1;
 for(auto &[i,v]:A){int s=importance[i]+2*(int(v.size())-1);if(s>best){best=s;x=i;}}
 assert(x);
 U y=0;int w=0;for(auto [i,s]:A[x])if(s>w){w=s;y=i;}
 int pivot=__builtin_ctz(x);
 G take;
 for(const auto &[z,M]:A)for(auto [v,t]:M)
  if(z==x&&v==y)continue;
  else if(z>>pivot&1)take[z^x][v^y]+=t;
  else take[z][v]+=t;
 int p=recurse(std::move(take),got+w);
 if(p)return p;
 A[x].erase(y);if(A[x].empty())A.erase(x);
 return recurse(std::move(A),got);
}
int main(){
 int n,ms;
 while(cin>>n>>target>>limit>>ms){
  G A;for(int j=0;j<n;j++){E x;cin>>x.x>>x.y>>x.w;A[x.x][x.y]+=x.w;}
  nodes=0;deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
  int p=recurse(std::move(A),0);
  cout<<p<<" "<<nodes<<"\n";
 }
}
