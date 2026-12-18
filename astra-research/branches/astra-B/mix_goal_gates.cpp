#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <tuple>
#include <utility>
#include <cstdint>
using namespace std;
using u64=uint64_t;
struct H{u64 a,b;bool operator==(H x)const{return a==x.a&&b==x.b;}};
H operator+(H a,H b){return {a.a+b.a,a.b+b.b};}
H operator-(H a,H b){return {a.a-b.a,a.b-b.b};}
H operator-(H a){return {0-a.a,0-a.b};}
struct Hash{size_t operator()(H h)const{return h.a^(h.b*0x9e3779b97f4a7c15ULL);}};
struct R{int a,sa,b,sb;};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int S,N;cin>>S>>N;
 vector<H> H0(S+N);
 for(auto &x:H0)cin>>x.a>>x.b;
 vector<int> p(N),wc(N);
 for(int j=0;j<N;j++)cin>>p[j]>>wc[j];
 unordered_map<H,int,Hash> lookup;
 for(int j=0;j<N;j++)assert(lookup.emplace(H0[S+j],j).second);
 vector<vector<R>> supports(N);
 auto support=[&](H h,int a,int ca,int b,int cb){
    auto q=lookup.find(h);if(q==lookup.end())return;
    if(q->second+S==a || q->second+S==b)return;
    auto& r=supports[q->second];
    if(r.size()<384)r.push_back({a,ca,b,cb});
 };
 for(int i=0;i<S+N;i++){
   support(H0[i],i,1,-1,0);support(-H0[i],i,-1,-1,0);
   for(int j=0;j<i;j++){
     H h=H0[i]+H0[j];support(h,i,1,j,1);support(-h,i,-1,j,-1);
     h=H0[i]-H0[j];support(h,i,1,j,-1);support(-h,i,-1,j,1);
   }
 }
 vector<bool> seen(S+N,true);
 fill(seen.begin()+S,seen.end(),false);
 for(int z=0;z<N;z++){
   int pick=-1,score=1<<27;R code={-1,0,-1,0};
   for(int t=0;t<N;t++)if(!seen[S+t]){
      int s=(p[t]<0||seen[S+p[t]])?wc[t]:1<<26;
      R r={-1,0,-1,0};
      for(auto x:supports[t])if(seen[x.a]&&(x.b<0||seen[x.b])){
         int v=x.b<0?0:1;
         if(v<s){s=v;r=x;}
         if(s==0)break;
      }
      if(s<score){pick=t;score=s;code=r;}
   }
   assert(pick>=0&&score<(1<<26));seen[S+pick]=true;
   cout<<pick<<" "<<code.a<<" "<<code.sa<<" "<<code.b<<" "<<code.sb<<"\n";
 }
}
