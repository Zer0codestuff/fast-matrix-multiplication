#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;using U=uint64_t;using B=__uint128_t;
struct V{B a=0,b=0;bool operator==(const V&x)const{return a==x.a&&b==x.b;}bool operator<(const V&x)const{return a<x.a||(a==x.a&&b<x.b);}operator bool()const{return a||b;}};
struct Hash{size_t operator()(const V&x)const{return U(x.a)^(U(x.a>>64)*0x9E3779B97F4A7C15ULL)^(U(x.b)*0xC2B2AE3D27D4EB4FULL)^(U(x.b>>64)*0x165667B19E3779F9ULL);}};
V add(V x,V y){return {(x.a&~(y.a|y.b))|(y.a&~(x.a|x.b))|(x.b&y.b),(x.b&~(y.a|y.b))|(y.b&~(x.a|x.b))|(x.a&y.a)};}
V scale(V x,int c){return c==1?x:c==2?V{x.b,x.a}:V{};}
int jt(V x){B t=x.a|x.b;if(!t)return -1;U u=t>>64;return u?127-__builtin_clzll(u):63-__builtin_clzll(U(t));}
int cf(V x,int j){return int(x.a>>j&1)+2*int(x.b>>j&1);}
B number(){string s;cin>>s;B x=0;for(char c:s)x=x*10+(c-'0');return x;}
string print(B x){string s;do{s+=char('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
struct Row{V k,y;int w;};struct Group{V k;vector<Row> R;int cap,score;};struct Cut{int penalty,i,j,k;};
vector<Row>P,witness;
U nodes=0,maxnodes,pruned=0;int target,kdim,root;
chrono::steady_clock::time_point deadline;
int addrank(array<V,128>&p,V x){int j;while((j=jt(x))>=0){int k=cf(x,j);if(p[j])x=add(x,scale(p[j],3-k));else{p[j]=scale(x,k);return 1;}}return 0;}
int rank_bound(const vector<Group>&G,const vector<char>&mark){
 int h=0,all=0,gcap=0;
 for(int i=0;i<int(G.size());i++)if(!mark[i]){gcap+=G[i].cap;for(auto p:G[i].R){h=max(h,p.w);all+=p.w;}}
 int deficit=0;
 for(int t=1;t<=h;t++){
  array<V,128>K{},A{};int k0=0,a0=0;
  for(int i=0;i<int(G.size());i++)if(!mark[i])for(auto p:G[i].R)if(p.w>=t){k0+=addrank(K,p.k);a0+=addrank(A,{p.k.a|(p.y.a<<kdim),p.k.b|(p.y.b<<kdim)});}
  deficit+=a0-k0;
 }
 return min(gcap,all-deficit);
}
int dfs(vector<Row>A,int gain){
 if(gain>=target){witness=P;return 2;}
 if(++nodes>maxnodes || ((nodes&127)==0 && chrono::steady_clock::now()>deadline))return 1;
 for(auto&v:A)if(v.k){int c=cf(v.k,jt(v.k));v.k=scale(v.k,c);v.y=scale(v.y,c);}
 sort(A.begin(),A.end(),[](auto u,auto v){return u.k==v.k?u.y<v.y:u.k<v.k;});vector<Group>G;int upper=0,zero=0;
 for(int i=0,j;i<int(A.size());i=j){
  int w=0;for(j=i;j<int(A.size())&&A[j].k==A[i].k&&A[j].y==A[i].y;j++)w+=A[j].w;
  if(!A[i].k){if(!A[i].y)gain+=w;continue;}
  if(!A[i].y)zero+=w;
  if(G.empty()||!(G.back().k==A[i].k))G.push_back({A[i].k,{},0,0});auto&g=G.back();g.R.push_back({A[i].k,A[i].y,w});g.cap=max(g.cap,w);
 }
 if(gain+zero>=target){witness=P;return 2;}
 for(auto&g:G)upper+=g.cap;
 if(gain+upper<target){pruned++;return 0;}
 vector<char> mark(G.size());int rk=rank_bound(G,mark);
 if(gain+rk<target){pruned++;return 0;}
 unordered_map<V,int,Hash>I;for(int i=0;i<int(G.size());i++)I[G[i].k]=i;
 vector<Cut>C;
 for(int i=0;i<int(G.size());i++)for(int j=i+1;j<int(G.size());j++)for(int s=1;s<=2;s++){
  V v=add(G[i].k,scale(G[j].k,s));if(!v)continue;int c=cf(v,jt(v));v=scale(v,c);auto x=I.find(v);
  if(x==I.end()||x->second<=j)continue;
  int k=x->second;auto &a=G[i],&b=G[j],&f=G[k];int mx=a.cap+b.cap+f.cap,cap=mx-min({a.cap,b.cap,f.cap});
  for(auto u:a.R)for(auto v:b.R)for(auto w:f.R)if(scale(add(u.y,scale(v.y,s)),c)==w.y)cap=max(cap,u.w+v.w+w.w);
  int cost=mx-cap;if(cost)C.push_back({cost,i,j,k});
  G[i].score+=3+cost;G[j].score+=3+cost;G[k].score+=3+cost;
 }
 sort(C.begin(),C.end(),[](auto a,auto b){return a.penalty>b.penalty;});int v0=0;
 for(auto p:C)if(!mark[p.i]&&!mark[p.j]&&!mark[p.k]){
  upper-=p.penalty;v0+=G[p.i].cap+G[p.j].cap+G[p.k].cap-p.penalty;mark[p.i]=mark[p.j]=mark[p.k]=1;
 }
 upper=min({upper,rk,v0+rank_bound(G,mark)});if(nodes==1)root=upper+gain;
 if(upper+gain<target){pruned++;return 0;}
 int i0=-1;
 for(int i=0;i<int(G.size());i++)if(i0<0||G[i].score+2*(int(G[i].R.size())-1)>G[i0].score+2*(int(G[i0].R.size())-1))i0=i;
 assert(i0>=0);auto c=G[i0];sort(c.R.begin(),c.R.end(),[](auto a,auto b){return a.w>b.w;});int j=jt(c.k);assert(cf(c.k,j)==1);
 for(auto p:c.R){
  vector<Row>Z;
  for(int i=0;i<int(G.size());i++)if(i!=i0)for(auto x:G[i].R){int r=cf(x.k,j);x.k=add(x.k,scale(p.k,(3-r)%3));x.y=add(x.y,scale(p.y,(3-r)%3));Z.push_back(x);}
  P.push_back(p);int x=dfs(move(Z),gain+p.w);P.pop_back();if(x)return x;
 }
 vector<Row>Z;for(int i=0;i<int(G.size());i++)if(i!=i0)for(auto v:G[i].R)Z.push_back(v);
 return dfs(move(Z),gain);
}
int main(){int n,ms;while(cin>>n>>kdim>>target>>maxnodes>>ms){assert(kdim<=90);vector<Row>A(n);for(auto&u:A){u.k.a=number();u.k.b=number();u.y.a=number();u.y.b=number();cin>>u.w;}
 nodes=pruned=root=0;P.clear();witness.clear();deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);int z=dfs(move(A),0);cout<<z<<" "<<nodes<<" "<<pruned<<" "<<root<<" "<<witness.size()<<"\n";
 for(auto p:witness)cout<<print(p.k.a)<<" "<<print(p.k.b)<<" "<<print(p.y.a)<<" "<<print(p.y.b)<<"\n";
}}
