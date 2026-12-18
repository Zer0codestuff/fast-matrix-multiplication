#include <cassert>
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <queue>
#include <numeric>
#include <vector>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
using namespace std;
using i64=long long;
using Row=vector<pair<int,i64>>;
struct K{
 int i,j,s;bool operator==(const K&o)const{return i==o.i&&j==o.j&&s==o.s;}
 bool operator<(const K&o)const{return tie(i,j,s)<tie(o.i,o.j,o.s);}
};
struct H{size_t operator()(K k)const{return (uint64_t(k.i)<<33)^(uint64_t(k.j)<<1)^(k.s>0);}};
struct Data{int score=0,used=0,vers=0;};
struct Rec{
 K k;Data d;bool operator<(const Rec&o)const{
   if(d.score!=o.d.score)return d.score<o.d.score;
   if(d.used!=o.d.used)return d.used<o.d.used;return o.k<k;
 }
};
struct Move{int keep; i64 c,h;int score; i64 size;};
int cost(i64 a){return abs(a)>1;}
Move best(i64 a,i64 b,int s,int weight){
 // h=x+s*y; retain y if c=a, or x if c=s*b.
 i64 y=b-s*a,x=a-s*b;
 int score0=(!y?weight:0)+cost(b)-cost(y);
 int score1=(!x?weight:0)+cost(a)-cost(x);
 i64 size0=abs(y)+abs(a),size1=abs(x)+abs(b);
 return (score0>score1||(score0==score1&&size0<=size1))?Move{1,y,a,score0,size0}:Move{0,x,s*b,score1,size1};
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int n,m,steps,weight;cin>>n>>m>>steps>>weight;
 vector<Row> W(m);vector<vector<int>> idx(n);
 for(int j=0;j<m;j++){
   int len;cin>>len;W[j].resize(len);
   for(auto &[x,c]:W[j]){cin>>x>>c;assert(0<=x&&x<n&&c&&abs(c)<(1LL<<56));idx[x].push_back(j);}
   assert(is_sorted(W[j].begin(),W[j].end()));
 }
 unordered_map<K,Data,H> T;unordered_set<K,H> dirty;vector<K> helpers;
 auto edit=[&](const Row&R,int rate,bool track){
  for(auto a=R.begin();a!=R.end();a++)for(auto b=a+1;b!=R.end();b++)for(int s:{-1,1}){
    auto f=best(a->second,b->second,s,weight);if(f.score<=0)continue;
    K z{a->first,b->first,s};auto& d=T[z];d.score+=rate*f.score;d.used+=rate;d.vers++;
    assert(d.score>=0&&d.used>=0);if(track)dirty.insert(z);
  }
 };
 priority_queue<Rec>P;
 auto install=[&](K k,Data d){if(d.score>weight && d.used>=2)P.push({k,d});};
 for(auto& R:W)edit(R,1,false);
 for(auto [k,d]:T)install(k,d);
 while(!P.empty()&&(steps<0||int(helpers.size())<steps)){
  auto[k,d]=P.top();P.pop();if(T[k].vers!=d.vers)continue;
  int nv=n+helpers.size();helpers.push_back(k);vector<int> use;
  const auto& rows=idx[k.i].size()<idx[k.j].size()?idx[k.i]:idx[k.j];
  for(int j:rows){
   Row& R=W[j];auto a=lower_bound(R.begin(),R.end(),pair<int,i64>(k.i,INT64_MIN));auto b=lower_bound(R.begin(),R.end(),pair<int,i64>(k.j,INT64_MIN));
   if(a==R.end()||b==R.end()||a->first!=k.i||b->first!=k.j)continue;
   auto f=best(a->second,b->second,k.s,weight);if(f.score<=0)continue;
   edit(R,-1,true);if(f.keep){b->second=f.c;R.erase(a);}else{a->second=f.c;R.erase(b);}
   if(!f.c){auto z=lower_bound(R.begin(),R.end(),pair<int,i64>(f.keep?k.j:k.i,INT64_MIN));assert(z!=R.end()&&z->second==0);R.erase(z);}
   R.push_back({nv,f.h});edit(R,1,true);use.push_back(j);
  }
  assert(int(use.size())==d.used);idx.push_back(move(use));
  for(K k:dirty)install(k,T[k]);dirty.clear();
  if(P.size()>5*T.size()+10000){decltype(P) p;P.swap(p);for(auto [k,d]:T)install(k,d);}
 }
 cout<<helpers.size()<<' '<<m<<' '<<T.size()<<'\n';
 for(K k:helpers)cout<<k.i<<' '<<k.j<<" 1 "<<k.s<<'\n';
 for(auto& R:W){cout<<R.size();for(auto [i,c]:R)cout<<' '<<i<<' '<<c;cout<<'\n';}
}
