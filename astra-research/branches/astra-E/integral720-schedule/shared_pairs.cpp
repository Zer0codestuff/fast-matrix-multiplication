#include <cassert>
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <map>
#include <queue>
#include <numeric>
#include <vector>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
using namespace std;
using i64=long long;
struct Key {
 int i,j;i64 a,b;
 bool operator==(const Key&q)const{return i==q.i&&j==q.j&&a==q.a&&b==q.b;}
 bool operator<(const Key&q)const{return tie(i,j,a,b)<tie(q.i,q.j,q.a,q.b);}
};
struct Hash {
 static uint64_t mix(uint64_t a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
 size_t operator()(const Key&k)const{return mix(((uint64_t)k.i<<32)|k.j)^mix(k.a+17)^mix(k.b+91);}
};
struct Data {int hits=0,steps=0,ver=0;};
struct Item {
 Key k;int score,hits,ver;
 bool operator<(const Item&q)const{
   if(score!=q.score)return score<q.score;
   if(hits!=q.hits)return hits<q.hits;
   return q.k<k;
 }
};
using Row=vector<pair<int,i64>>;
Key key(const auto*x,const auto*y,i64&g) {
   assert(x->first<y->first&&x->second&&y->second);
   g=gcd((i64)abs(x->second),(i64)abs(y->second));if(x->second<0)g=-g;
   return {x->first,y->first,x->second/g,y->second/g};
}
int scalar(i64 a){return abs(a)!=1;}
int main() {
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int n,m,mode,limit,weight;cin>>n>>m>>mode>>limit>>weight;
 vector<Row> W(m);vector<vector<int>> idx(n);
 for(int j=0;j<m;j++) {
    int len;cin>>len;assert(len>0);
    W[j].resize(len);
    for(auto& [x,c]:W[j]){cin>>x>>c;assert(0<=x&&x<n&&c);idx[x].push_back(j);}
    assert(is_sorted(W[j].begin(),W[j].end()));
 }
 vector<Key> helpers;unordered_map<Key,Data,Hash> table;
 auto allowed=[&](Key k){return mode==2||(mode==1&&abs(k.a)==1&&abs(k.b)==1);};
 auto ms=[&](Key k,Data d){return weight*(d.hits-1)+d.steps-scalar(k.a)-scalar(k.b);};
 unordered_set<Key,Hash> changed;
 auto edge=[&](const Row::value_type&i,const Row::value_type&j,int sign,bool mark) {
    i64 gg;Key k=i.first<j.first ? key(&i,&j,gg) : key(&j,&i,gg);
    if(!allowed(k))return;
    auto &p=table[k];p.hits+=sign;p.steps+=sign*(scalar(i.second)+scalar(j.second)-scalar(gg));
    assert(p.hits>=0);p.ver++;if(mark)changed.insert(k);
 };
 auto edit=[&](const Row&R,int sign,bool mark) {
    for(auto i=R.begin();i!=R.end();i++)for(auto j=i+1;j!=R.end();j++)
      edge(*i,*j,sign,mark);
 };
 priority_queue<Item> heap;
 auto install=[&](const Key&k,Data d){if(d.hits>1){int s=ms(k,d);if(s>0)heap.push({k,s,d.hits,d.ver});}};
 if(mode) {
    for(const Row&R:W)edit(R,1,false);
    for(const auto &[k,d]:table)install(k,d);
 }
 while(!heap.empty()&&(limit<0||int(helpers.size())<limit)) {
    Item it=heap.top();heap.pop();Key k=it.k;
    auto d=table[k];
    if(it.ver!=d.ver)continue;
    int new_id=n+helpers.size();helpers.push_back(k);
    const vector<int>&scan=idx[k.i].size()<idx[k.j].size()?idx[k.i]:idx[k.j];
    vector<int> occ;
    for(int j:scan) {
      Row&R=W[j];
      auto a=lower_bound(R.begin(),R.end(),pair<int,i64>(k.i,INT64_MIN));
      auto b=lower_bound(R.begin(),R.end(),pair<int,i64>(k.j,INT64_MIN));
      if(a==R.end()||b==R.end()||a->first!=k.i||b->first!=k.j)continue;
      i64 g;Key t=key(&*a,&*b,g);
      if(!(t==k))continue;
      edge(*a,*b,-1,true);
      for(auto u=R.begin();u!=R.end();++u)if(u!=a&&u!=b){edge(*a,*u,-1,true);edge(*b,*u,-1,true);}
      R.erase(b);R.erase(a);
      Row::value_type h{new_id,g};for(auto u=R.begin();u!=R.end();++u)edge(*u,h,1,true);
      R.push_back(h);occ.push_back(j);
    }
    assert(int(occ.size())==d.hits);idx.push_back(move(occ));
    for(auto &k:changed)install(k,table[k]);changed.clear();
    if(heap.size()>5*table.size()+10000){
       decltype(heap) blank;heap.swap(blank);
       for(const auto &[k,d]:table)install(k,d);
    }
 }
 cout<<helpers.size()<<" "<<W.size()<<" "<<table.size()<<"\n";
 for(Key k:helpers)cout<<k.i<<" "<<k.j<<" "<<k.a<<" "<<k.b<<"\n";
 for(const Row &r:W){cout<<r.size();for(auto [i,c]:r)cout<<" "<<i<<" "<<c;cout<<"\n";}
}
