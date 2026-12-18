#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <cstdint>
using namespace std;
using u64=uint64_t;
struct H {u64 a,b;bool operator==(H x)const{return a==x.a&&b==x.b;}};
H operator+(H a,H b){return {a.a+b.a,a.b+b.b};}
H operator-(H a,H b){return {a.a-b.a,a.b-b.b};}
H scal(H x,int k){return {x.a*(u64)k,x.b*(u64)k};}
struct Hash { size_t operator()(H h)const{return h.a^(h.b*0x9e3779b97f4a7c15ULL);}};
struct R{int cost=1<<27;int a=-1,ca=0,b=-1,cb=0;};
struct Edge{int cost=1<<27;int kind=0,p=-1,sgn=0,id=0,ori=0;R r;};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int S,N,C;cin>>S>>N>>C;
 vector<H> vals(S),goals(N);
 for(auto &x:vals)cin>>x.a>>x.b;
 for(auto &x:goals)cin>>x.a>>x.b;
 vector<int> pool(C);for(int &x:pool)cin>>x;
 unordered_map<H,R,Hash> repr;
 auto put=[&](H h,R r){
   auto p=repr.emplace(h,r);
   if(!p.second&&r.cost<p.first->second.cost)p.first->second=r;
 };
 for(int i=0;i<S;i++)for(int k:{1,-1,2,-2,3,-3,4,-4})
    put(scal(vals[i],k),{abs(k)==1?0:1,i,k,-1,0});
 for(int j=0;j<C;j++)for(int h=0;h<j;h++){
   int a=pool[j],b=pool[h];
   for(int e:{1,-1})for(int d:{1,-1}) put(scal(vals[a],e)+scal(vals[b],d),{1,a,e,b,d});
 }
 vector<vector<pair<int,Edge>>> old(N);
 vector<Edge> best(N);vector<bool>marked(N);
 for(int j=0;j<N;j++){
   int i,p,s,c;cin>>i>>p>>s>>c;
   assert(0<=i&&i<N&&p<N&&i!=p);
   Edge E={c,0,p,s,j,1,{}};
   if(p<0)best[i]=E;
   else{
     old[p].push_back({i,E});
     old[i].push_back({p,{c,0,i,s,j,-s,{}}});
   }
 }
 auto get=[&](H x) -> R {
   auto val=repr.find(x);if(val==repr.end())return {};return val->second;
 };
 for(int i=0;i<N;i++){R r=get(goals[i]);if(r.cost<best[i].cost)best[i]={r.cost,1,-1,0,0,0,r};}
 for(int z=0;z<N;z++){
   int i=-1;
   for(int k=0;k<N;k++)if(!marked[k]&&(i<0||best[k].cost<best[i].cost))i=k;
   assert(i>=0&&best[i].cost<(1<<26));marked[i]=true;
   auto e=best[i];cout<<i<<" "<<e.p<<" "<<e.sgn<<" "<<e.kind<<" "<<e.id<<" "<<e.ori<<" "
                       <<e.r.a<<" "<<e.r.ca<<" "<<e.r.b<<" "<<e.r.cb<<"\n";
   for(auto &[y,o]:old[i])if(!marked[y]&&o.cost<best[y].cost)best[y]=o;
   for(int j=0;j<N;j++)if(!marked[j])for(int s:{1,-1}){
     R r=get(goals[j]-scal(goals[i],s));
     if(r.cost+1<best[j].cost)best[j]={r.cost+1,1,i,s,0,0,r};
   }
 }
}
