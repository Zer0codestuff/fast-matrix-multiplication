#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <cassert>
using namespace std;
using ul=uint64_t;
struct X {array<ul,4> v{};
 bool operator==(const X&o)const{return v==o.v;}
 bool operator<(const X&o)const{return v<o.v;}
 explicit operator bool()const{return v[0]|v[1]|v[2]|v[3];}
 X operator^(const X&o)const{X z;for(int i=0;i<4;i++)z.v[i]=v[i]^o.v[i];return z;}
 int top()const{for(int j=3;j>=0;j--)if(v[j])return 64*j+63-__builtin_clzll(v[j]);return -1;}
 void set(int j){v[j>>6]|=1ULL<<(j&63);}
 int chunk(int j,int w)const{
  auto x=v[j>>6]>>(j&63);
  if((j&63)+w>64)x|=v[(j>>6)+1]<<(64-(j&63));
  return x&((1<<w)-1);
 }
 bool at(int j)const{return v[j>>6]>>(j&63)&1;}
};
struct H {size_t operator()(const X&x)const{ul h=0x9e3779b97f4a7c15ULL;for(auto u:x.v)h=((h^u)*0xd6e8feb86659fd93ULL)^(h>>33);return h;}};
struct El{array<X,256> d{};vector<int> p;
 bool add(X z){while(z){int i=z.top();if(!d[i]){d[i]=z;p.push_back(i);return true;}z=z^d[i];}return false;}
 void setup(){sort(p.rbegin(),p.rend());}
 X rem(X z)const{for(int i:p)if(z.at(i))z=z^d[i];return z;}
};
int m,k,limit;
ul slice_budget,visited_slices;
array<int,5>nodes{},uncertain{};
vector<X> witness;
unordered_set<X,H> dummy;
unordered_set<string> closed;
X dyad(int a,int b){X x;for(;a;a&=a-1){
 int q=k*__builtin_ctz(a),w=q&63;x.v[q>>6]|=ul(b)<<w;
 if(w+k>64)x.v[(q>>6)+1]|=ul(b)>>(64-w);
}return x;}
int low(X x){int a=0,b=0;for(int i=0;i<m;i++){
 int u=x.chunk(i*k,k);if(!u)continue;
 if(!a)a=u;else if(a!=u){if(!b)b=u;else if(b!=u&&(a^b)!=u)return 3;}}
 return b?2:a?1:0;
}
vector<X> span(const vector<X>&V){vector<X>S{X{}};for(auto z:V){int h=S.size();for(int i=0;i<h;i++)S.push_back(z^S[i]);}return S;}
string key(El E, int e){
 E.setup();string s(1,char(e));
 for(int p:E.p){X x=E.d[p];for(int j:E.p)if(j<p&&x.at(j))x=x^E.d[j];
  for(ul v:x.v)for(int j=0;j<8;j++)s+=char(v>>(8*j));
 }
 return s;
}
// 0=CLOSED, 1=OPEN (not exhaustively branched), 2=FOUND.
struct Small{
 X p{};vector<X> d;
 void add(X z){for(auto x:d)if(z.at(x.top()))z=z^x;if(z){
  int i=z.top();auto h=find_if(d.begin(),d.end(),[&](X x){return x.top()<i;});d.insert(h,z);
 }}
};
int search(vector<X>& V,int e){
 if(e<0||e>4)return 1;
 int n=V.size();if(n>18 || visited_slices+(1ULL<<n)>slice_budget){++uncertain[e];return 1;}
 El W,N;for(X x:V)W.add(x);assert((int)W.p.size()==n);W.setup();
 auto sig=key(W,e);if(closed.count(sig))return 0;
 ++nodes[e];visited_slices+=1ULL<<n;
 auto S=span(V);
 vector<X>native,S2;
 for(X v:S)if(v){
  int t=low(v);
  if(t==1){if(N.add(v))native.push_back(v);}
  else if(t==2&&e)S2.push_back(v);
 }
 int def=n-N.p.size();
 if(!def){witness=native;return 2;}
 if(!e){closed.insert(sig);return 0;}
 N.setup();
 bool complete=def>((1<<e)-1-e);
 if(!complete)++uncertain[e];
 unordered_map<X,Small,H> P;
 for(X x:S2){
  X dif=N.rem(x);if(!dif)continue;
  int r0=0,r1=0,u0=0,u1=0;
  for(int j=0;j<m;j++){
   int u=x.chunk(j*k,k);if(!u)continue;if(!r0)r0=u;else if(u!=r0){r1=u;break;}
  }
  for(int j=0;j<m;j++){
   int u=x.chunk(j*k,k);if(!u)continue;
   if(u!=r1)u0|=1<<j;if(u!=r0)u1|=1<<j;
  }
  X p=dyad(u0,r0),q=dyad(u1,r1);assert((p^q)==x);
  for(X a:{p,dyad(u0,r0^r1),dyad(u1,r0^r1)}){
   X f=W.rem(a);assert(f);auto &z=P[f];z.p=a;z.add(dif);
  }
 }
 vector<X> Q;for(auto &[f,x]:P)Q.push_back(f);
 sort(Q.begin(),Q.end());
 auto audit=[&](const vector<X>&L,int dim){
  El E=N;auto J=native;
  for(X f:L)for(X z:S)if(low(z^f)==1&&E.add(z^f)){
   J.push_back(z^f);
   if((int)J.size()==n+dim){witness=J;return 2;}
  }
  return 0;
 };
 if(e==1){
  for(X f:Q)if((int)P.at(f).d.size()>=def){
   if(visited_slices+(1ULL<<n)>slice_budget){++uncertain[e];return 1;}
   visited_slices+=1ULL<<n;
   int t=audit({f},1);assert(t==2);return t;
  }
  closed.insert(sig);return 0;
 }
 if(e==2){
  // If two productive flags are present, handle their whole line at once.
  for(int i=0;i<(int)Q.size();i++)for(int j=i+1;j<(int)Q.size();j++){
   X x=Q[i],y=Q[j],z=x^y;
   auto f=P.find(z);if(f!=P.end()&&z<y)continue;
   Small D;for(X a:P.at(x).d)D.add(a);for(X a:P.at(y).d)D.add(a);
   if(f!=P.end())for(X a:f->second.d)D.add(a);
   if((int)D.d.size()<def-1)continue;
   auto d=3ULL<<n;
   if(visited_slices+d>slice_budget){++uncertain[e];return 1;}
   visited_slices+=d;
   if(audit({x,y,z},2)==2)return 2;
  }
 }
 for(X f:Q){
  const auto &v=P.at(f);
  if(e==2&&(int)v.d.size()<def-1)continue;
  V.push_back(v.p);int t=search(V,e-1);V.pop_back();if(t==2)return 2;if(t==1)complete=false;
 }
 if(complete){closed.insert(sig);return 0;}
 return 1;
}
int main(){
 int n,e;
 while(cin>>n>>m>>k>>e>>slice_budget){
  if(m*k>=256||m>=25||k>=25||n>=19||e>4||e<0)return 2;
  vector<X>V(n);for(X&x:V)for(ul&z:x.v)cin>>z;
  nodes={};uncertain={};closed.clear();witness.clear();visited_slices=0;
  int result=search(V,e);
  cout<<result<<" "<<visited_slices;
  for(auto a:nodes)cout<<" "<<a;
  for(auto a:uncertain)cout<<" "<<a;
  cout<<" "<<witness.size()<<'\n';
  for(X a:witness)cout<<a.v[0]<<" "<<a.v[1]<<" "<<a.v[2]<<" "<<a.v[3]<<'\n';
 }
}
