#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <algorithm>
#include <map>
#include <cassert>
using namespace std;
using ul=uint64_t;
using U=__uint128_t;
struct R {
 U a=0;
 uint16_t s,t;
 bool operator<(const R&y)const{return a<y.a;}
};
int pivot(U x){ul a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll(ul(x>>64));}
struct G{
 array<U,128>M{};vector<int>P;
 U reduce(U x)const{for(int j:P)if(x>>j&1)x^=M[j];return x;}
 G()=default;
 bool add(U x){x=reduce(x);if(!x)return false;int p=pivot(x);M[p]=x;P.push_back(p);sort(P.begin(),P.end());return true;}
};
int main(){
 int n,m,k,s;
 while(cin>>n>>m>>k>>s){
  G W,N;for(int i=0;i<n;i++){ul a,b;cin>>a>>b;W.add(U(a)|(U(b)<<64));}
  assert((int)W.P.size()==n);
  auto dyad=[&](int a,int b){U z=0;while(a){int i=__builtin_ctz(a);z|=U(b)<<(i*k);a^=1<<i;}return z;};
  vector<R> F;F.reserve(((1U<<m)-1)*((1U<<k)-1));
  for(int a=1;a<(1<<m);a++){
   vector<U>D(1<<k);for(int i=0;i<k;i++)D[1<<i]=W.reduce(dyad(a,1<<i));
   for(int b=1;b<(1<<k);b++){
    int j=b&-b;
    if(j!=b)D[b]=D[j]^D[b^j];
    if(D[b])F.push_back({D[b],(uint16_t)a,(uint16_t)b});else N.add(dyad(a,b));
   }
  }
  sort(F.begin(),F.end());
  struct C{int start,end;G v;};
  map<U,C> Bags;
  int need=n-N.P.size(),unit=0,large=0,checks=0,w=0,spanmax=0,planes=0;
  auto lift=[&](int i){return dyad(F[i].s,F[i].t);};
  for(int i=0,j;i<(int)F.size();i=j){
   for(j=i+1;j<(int)F.size()&&F[i].a==F[j].a;j++){}
   if(j==i+1)continue;
   G g;for(int y=i+1;y<j;y++)g.add(N.reduce(lift(y)^lift(i)));
   if(g.P.empty())continue;
   large=max(large,(int)g.P.size());if((int)g.P.size()>=need)++unit;
   Bags.emplace(F[i].a,C{i,j,g});
  }
  assert(need>0&&unit==0);
  if(s==2){
   assert(large<need-1);
   for(auto i=Bags.begin();i!=Bags.end();++i)for(auto j=next(i);j!=Bags.end();++j){
    U a=i->first,b=j->first,c=a^b;
    auto q=Bags.find(c);if(q!=Bags.end()&&c<b)continue;
    ++planes;G gg;
    for(const G*g:{&i->second.v,&j->second.v})for(int p:g->P)gg.add(g->M[p]);
    if(q!=Bags.end())for(int p:q->second.v.P)gg.add(q->second.v.M[p]);
    spanmax=max(spanmax,int(gg.P.size()));
    if((int)gg.P.size()<need-1)continue;
    G E=N;for(int p:gg.P)E.add(gg.M[p]);
    for(U x:{a,b,c}){
     auto z=lower_bound(F.begin(),F.end(),R{x,0,0});
     if(z!=F.end()&&z->a==x)E.add(lift(z-F.begin()));
    }
    ++checks;if((int)E.P.size()==n+2)++w;
   }
  }
  cout<<((1U<<m)-1)*((1U<<k)-1)<<" "<<Bags.size()<<" "<<large<<" "<<planes<<" "<<spanmax<<" "<<checks<<" "<<w<<"\n";
 }
}
