#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <random>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
struct P { int u,v,s;};
using Row=vector<pair<int,int>>;
using Set=vector<Row>;
struct Entry {int u,v,s,count,sumlen;};
struct Result{int rank;vector<P> heap;Set res;};
constexpr uint64_t base=1ULL<<21;
uint64_t code(int u,int v,int s){return (((uint64_t)u*base+v)<<1)|(s<0);}
Result solve(const Set& K,int n,uint64_t seed,int mode){
    Set T=K;vector<P> R;mt19937_64 rng(seed);
    int h=n;
    for(;;){
      unordered_map<uint64_t,Entry> pool;
      for(auto&A:T)for(int i=0;i<int(A.size());i++)for(int j=i+1;j<int(A.size());j++){
        auto [u,x]=A[i];auto[v,y]=A[j];int s=x*y;assert(u<v);
        auto k=code(u,v,s);auto [a,b]=pool.try_emplace(k,Entry{u,v,s,0,0});a->second.count++;a->second.sumlen+=A.size();
      }
      int best=1;for(auto &a:pool)best=max(best,a.second.count);
      if(best<2)break;
      int b0=(mode>1&&best>=3&&(rng()%10)<3)?best-1:best;int low=0;
      bool use_length=(mode==3&&(rng()%5)<2);
      if(use_length)for(auto &z:pool)if(z.second.count>=b0)low=max(low,z.second.sumlen);
      vector<Entry> L;
      for(auto &z:pool)if(z.second.count>=b0&&(!use_length||z.second.sumlen==low))L.push_back(z.second);
      sort(L.begin(),L.end(),[](auto a,auto b){return tie(a.u,a.v,a.s)<tie(b.u,b.v,b.s);});
      auto [u,v,s,count,sl]=L[mode? rng()%L.size():0];R.push_back({u,v,s});
      int actually=0;
      for(auto&A:T){
        auto x=lower_bound(A.begin(),A.end(),pair<int,int>{u,-2});auto y=lower_bound(A.begin(),A.end(),pair<int,int>{v,-2});
        if(x==A.end()||x->first!=u||y==A.end()||y->first!=v||x->second*y->second!=s)continue;
        int k=x->second;A.erase(y);A.erase(x);A.push_back({h,k});actually++;
      }
      assert(actually==count);h++;
    }
    int z=R.size();for(auto&A:T)z+=max(0,int(A.size())-1);
    return {z,R,T};
}
int main(){
 int n,m,K;cin>>n>>m>>K;
 Set X(m);
 for(auto&A:X){int r;cin>>r;for(int j=0;j<r;j++){int u,s;cin>>u>>s;assert(u<n&&abs(s)==1);A.push_back({u,s});}sort(A.begin(),A.end());}
 Result best=solve(X,n,0,0);int start=best.rank,chosen=0;
 for(int k=1;k<=K;k++){
    auto q=solve(X,n,0x6a09e667f3bcc909ULL*k,k%3+1);
    if(q.rank<best.rank){best=q;chosen=k;}
 }
 cout<<start<<" "<<best.rank<<" "<<best.heap.size()<<" "<<chosen<<"\n";
 for(auto h:best.heap)cout<<h.u<<" "<<h.v<<" "<<h.s<<"\n";
 for(auto&A:best.res){cout<<A.size();for(auto[u,s]:A)cout<<" "<<u<<" "<<s;cout<<"\n";}
}
