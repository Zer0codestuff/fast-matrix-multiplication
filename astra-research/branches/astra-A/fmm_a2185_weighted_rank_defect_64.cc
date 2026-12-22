#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <cstdint>
#include <tuple>
using namespace std;
using K=uint64_t;
using U=uint64_t;
struct Row{K k;U y;int w;};
struct Group{K k;vector<Row> R;int cap;int score=0;};
struct Cut{int deficit,a,b,c;};
uint64_t nodes=0,limit=0,pruned=0,root_bound=0;
long long tetra=0;
int target=0;
vector<Row> P,witness;
chrono::steady_clock::time_point deadline;
int rank_cap(const vector<Group>&G,const vector<char>&ignore){
 int maxw=0,all=0,gcap=0;
 for(int i=0;i<int(G.size());i++)if(!ignore[i]){
  gcap+=G[i].cap;
  for(auto p:G[i].R){all+=p.w;maxw=max(maxw,p.w);}
 }
 int cost=0;
 for(int minw=1;minw<=maxw;minw++){
  array<K,64>E{};array<__uint128_t,128>F{};int nK=0,nF=0;
  for(int i=0;i<int(G.size());i++)if(!ignore[i])for(Row p:G[i].R)if(p.w>=minw){
   K x=p.k;
   while(x){int j=63-__builtin_clzll(x);if(!E[j]){E[j]=x;++nK;break;}x^=E[j];}
   __uint128_t y=(__uint128_t(p.y)<<64)|p.k;
   while(y){
    U u=y>>64;int j=u?127-__builtin_clzll(u):63-__builtin_clzll(U(y));
    if(!F[j]){F[j]=y;++nF;break;}y^=F[j];
   }
  }
  cost+=nF-nK;
 }
 return min(gcap,all-cost);
}
int recurse(vector<Row> A,int gain){
 if(gain>=target){witness=P;return 2;}
 if(++nodes>limit||(nodes%1024==0&&chrono::steady_clock::now()>deadline))return 1;
 // Coalesce rows as pivoting can make two new conditions identical.
 sort(A.begin(),A.end(),[](auto a,auto b){return tie(a.k,a.y)<tie(b.k,b.y);});
 vector<Group> G;int upper=0;
 for(size_t i=0,j;i<A.size();i=j){
  for(j=i+1;j<A.size()&&A[j].k==A[i].k&&A[j].y==A[i].y;j++){}
  if(!A[i].k){if(!A[i].y)for(size_t l=i;l<j;l++)gain+=A[l].w;continue;}
  int w=0;for(size_t l=i;l<j;l++)w+=A[l].w;
  if(G.empty()||G.back().k!=A[i].k)G.push_back(Group{A[i].k,{},0,0});
  auto &g=G.back();g.R.push_back({A[i].k,A[i].y,w});g.cap=max(g.cap,w);
 }
 if(gain>=target){witness=P;return 2;}
 int zero=0;
 for(auto &g:G)for(auto p:g.R)if(!p.y)zero+=p.w;
 if(zero+gain>=target){witness=P;return 2;}
 for(auto &g:G)upper+=g.cap;
 if(gain+upper<target){++pruned;return 0;}
 unordered_map<K,int> I;I.reserve(G.size()*2+1);
 for(int i=0;i<int(G.size());i++)I.emplace(G[i].k,i);
 vector<Cut>cuts;
 for(int i=0;i<int(G.size());i++)for(int j=i+1;j<int(G.size());j++){
  auto f=I.find(G[i].k^G[j].k);if(f==I.end()||f->second<=j)continue;
  int k=f->second;auto &u=G[i],&v=G[j],&w=G[k];
  int ideal=u.cap+v.cap+w.cap;
  int cap=ideal-min({u.cap,v.cap,w.cap});
  for(auto a:u.R)for(auto b:v.R)for(auto c:w.R)if((a.y^b.y)==c.y)cap=max(cap,a.w+b.w+c.w);
  int d=ideal-cap;if(d)cuts.push_back({d,i,j,k});
  G[i].score+=3+d;G[j].score+=3+d;G[k].score+=3+d;
 }
 sort(cuts.begin(),cuts.end(),[](auto a,auto b){return a.deficit>b.deficit;});
 vector<char> mark(G.size());
 int max_rank=rank_cap(G,mark);
 if(gain+max_rank<target){++pruned;return 0;}
 int cut_cost=0;
 for(auto c:cuts)if(!mark[c.a]&&!mark[c.b]&&!mark[c.c]){
  upper-=c.deficit;cut_cost+=G[c.a].cap+G[c.b].cap+G[c.c].cap-c.deficit;mark[c.a]=mark[c.b]=mark[c.c]=1;
 }
 upper=min({upper,max_rank,cut_cost+rank_cap(G,mark)});
 if(nodes==1)root_bound=gain+upper;
 if(gain+upper<target){++pruned;return 0;}
 int w=-1;
 for(int i=0;i<int(G.size());i++){
  const auto &g=G[i];
  if(w<0||g.score+2*(int(g.R.size())-1)>G[w].score+2*(int(G[w].R.size())-1))w=i;
 }
 assert(w>=0);
 auto g=G[w];sort(g.R.begin(),g.R.end(),[](auto a,auto b){return a.w>b.w||(a.w==b.w&&a.y<b.y);});
 int pivot=63-__builtin_clzll(g.k);
 for(auto candidate:g.R){
  vector<Row>B;B.reserve(A.size());
  for(int j=0;j<int(G.size());j++)if(j!=w)for(auto p:G[j].R){
   if(p.k>>pivot&1){p.k^=candidate.k;p.y^=candidate.y;}
   B.push_back(p);
  }
  P.push_back(candidate);
  int x=recurse(move(B),gain+candidate.w);P.pop_back();
  if(x)return x;
 }
 int g0=G[w].cap;
 // Choosing none in this branch means ignoring this cohort in the
 // objective, not adding inequalities. Any genuine solution in this
 // branch has zero credit from this group, so this is a safe relaxation.

 int raw=0;for(auto u:G)raw+=u.cap;
 if(gain+raw-g0<target){++pruned;return 0;}
 vector<Row>B;B.reserve(A.size());
 for(int j=0;j<int(G.size());j++)if(j!=w)for(auto p:G[j].R)B.push_back(p);
 return recurse(move(B),gain);
}
int main(){
 int n,ms;
 while(cin>>n>>target>>limit>>ms){
  vector<Row>A(n);for(auto &u:A)cin>>u.k>>u.y>>u.w;
  nodes=0;pruned=0;root_bound=0;P.clear();witness.clear();
  deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
  int result=recurse(move(A),0);
  cout<<result<<" "<<nodes<<" "<<pruned<<" "<<root_bound<<" "<<witness.size()<<'\n';
  for(auto x:witness)cout<<x.k<<" "<<x.y<<"\n";
 }
}
