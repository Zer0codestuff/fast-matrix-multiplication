#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <cassert>
using namespace std;
using U=uint64_t;
struct X{
 U a=0,b=0;
 bool operator==(const X&o)const {return a==o.a&&b==o.b;}
 bool operator!=(const X&o)const{return !(*this==o);}
 bool operator<(const X&o)const{return a==o.a?b<o.b:a<o.a;}
 explicit operator bool()const{return a|b;}
 int top()const{assert(a|b);return 63-__builtin_clzll(a|b);}
 X neg()const{return {b,a};}
 X norm()const{return (b>>top()&1)?neg():*this;}
 X scl(int s)const{return s==1?*this:s==2?neg():X{};}
 X operator+(const X&y)const{
  U c=~(a|b),d=~(y.a|y.b);
  return {(a&d)|(y.a&c)|(b&y.b),(b&d)|(y.b&c)|(a&y.a)};
 }
};
struct H{size_t operator()(const X&x)const {return (x.a*0xd6e8feb86659fd93ULL)^(x.b*0x9e3779b97f4a7c15ULL);}};
struct Elim{
 array<X,64> e{}; int n=0;
 X proj(X y)const{
  for(int j=63;j>=0;--j)if(e[j]){
   if(y.a>>j&1)y=y+e[j].neg();
   else if(y.b>>j&1)y=y+e[j];
  }
  return y;
 }
 bool add(X y){
  while(y){int j=y.top();y=y.norm();if(!e[j]){e[j]=y;++n;return true;}y=y+e[j].neg();}
  return false;
 }
};
struct D{
 X rep{};
 vector<X> v;
 bool add(X y){
  for(const X& q:v){
   int j=q.top();
   if(y.a>>j&1)y=y+q.neg();
   else if(y.b>>j&1)y=y+q;
  }
  if(!y)return false;
  y=y.norm(); auto at=find_if(v.begin(),v.end(),[&](X q){return q.top()<y.top();});v.insert(at,y);return true;
 }
};
int m,k,n;
X column(X w,int j){X out;for(int i=0;i<m;i++){out.a|=((w.a>>(i*k+j))&1)<<i;out.b|=((w.b>>(i*k+j))&1)<<i;}return out;}
X row(X w,int i){const U b=(1ULL<<k)-1;return {(w.a>>(i*k))&b,(w.b>>(i*k))&b};}
X dyad(X u,X v){X w;for(int i=0;i<m;i++){
 if(u.a>>i&1){w.a|=v.a<<(i*k);w.b|=v.b<<(i*k);}
 else if(u.b>>i&1){w.a|=v.b<<(i*k);w.b|=v.a<<(i*k);}
}return w;}
int lowrank(X w){
 Elim E;for(int i=0;i<m;i++){E.add(row(w,i));if(E.n>2)return 3;}return E.n;
}
vector<X> span(vector<X> x){
 vector<X> R(1);for(X z:x){int b=(int)R.size();for(int i=0;i<b;i++){R.push_back(R[i]+z);R.push_back(R[i]+z.neg());}}return R;
}
X rank1_coset(X z, const vector<X>&W){
 for(auto w:W)if(lowrank(z+w)==1)return z+w;
 return {};
}
int main(){
 while(cin>>n>>m>>k){
  if(m*k>=64||n>12||k>=16||m>=16)return 2;
  vector<X> s(n);Elim W,N;for(auto &u:s){cin>>u.a>>u.b;W.add(u);}
  assert(W.n==n);
  auto S=span(s);int exact2=0,n1=0,outside2=0;
  vector<X> V;
  for(X w:S)if(w&&w==w.norm()){
   int d=lowrank(w);
   if(d==1){N.add(w);++n1;}
   else if(d==2){V.push_back(w);++exact2;}
  }
  unordered_map<X,D,H> F;
  for(X w:V){
   X dif=N.proj(w);if(!dif)continue;++outside2;
   X a,b;
   for(int j=0;j<k;j++){X u=column(w,j);if(!u)continue;
     if(!a)a=u;else if(a.norm()!=u.norm()){b=u;break;}
   }
   assert(a&&b);
   auto P=span({a,b});unordered_map<X,pair<int,int>,H> index;
   for(int x=0;x<3;x++)for(int y=0;y<3;y++)index[a.scl(x)+b.scl(y)]={x,y};
   X v1,v2;
   for(int j=0;j<k;j++){
    auto [x,y]=index.at(column(w,j));
    if(x==1)v1.a|=1ULL<<j;if(x==2)v1.b|=1ULL<<j;
    if(y==1)v2.a|=1ULL<<j;if(y==2)v2.b|=1ULL<<j;
   }
   assert(dyad(a,v1)+dyad(b,v2)==w);
   for(X u:P)if(u)for(X v:P)if(v&&u.norm()!=v.norm()){
    auto [x,y]=index.at(u);auto [z,t]=index.at(v);
    int d=(x*t-y*z+9)%3;assert(d);
    X c=(v1.scl(t)+v2.scl((3-z)%3)).scl(d);
    X p=dyad(u,c);
    X qp=W.proj(p);assert(qp);
    X key=qp.norm();
    auto &dst=F[key];
    dst.add(dif);
    if(!dst.rep)dst.rep=(key==qp?p:p.neg());
   }
  }
  int need=n-N.n,maxd=0,maxd2=0,nline=0,nexact=0,win=0;
  int heavy=0;
  vector<X>K;
  for(const auto &[z,q]:F){K.push_back(z);maxd=max(maxd,int(q.v.size()));if(int(q.v.size())>=need-2)++heavy;
   if(int(q.v.size())>=need){win=1;++nexact;}
  }
  // With >=1 missing native direction, a productive singleton is necessary
  // on a quotient plane whenever need > 2. Generic case with heavy single
  // flags is deliberately left open by this implementation.
  setvbuf(stdout,nullptr,_IOLBF,0);
  sort(K.begin(),K.end());
  auto check=[&](X x,X y){
   array<X,4>L{x,y,(x+y).norm(),(x+y.neg()).norm()};
   sort(L.begin(),L.end());array<const D*,4> P{};
   D d;
   int nz=0,ia=-1,ib=-1;
   for(int i=0;i<4;i++){auto f=F.find(L[i]);if(f==F.end())continue;P[i]=&f->second;if(nz==0)ia=i;if(nz==1)ib=i;++nz;}
   if(L[ia]!=x||L[ib]!=y)return false;
   ++nline;
   for(auto p:P)if(p)for(X w:p->v)d.add(w);
   maxd2=max(maxd2,int(d.v.size()));
   if(int(d.v.size())<need-2)return false;
   ++nexact;
   Elim E=N;
   for(X w:d.v)E.add(w);
   for(int i=0;i<4;i++)if(P[i])E.add(P[i]->rep);else E.add(rank1_coset(L[i],S));
   if(E.n==n+2){win=2;return true;}return false;
  };
  if(!win&&need>2)for(size_t i=0;i<K.size()&&!win;i++)for(size_t j=i+1;j<K.size()&&!win;j++)check(K[i],K[j]);
  cout<<n<<" "<<m<<" "<<k<<" "<<n1<<" "<<N.n<<" "<<exact2<<" "<<outside2<<" "<<K.size()<<" "<<maxd<<" "<<nline<<" "<<maxd2<<" "<<nexact<<" "<<heavy<<" "<<win<<"\n";
 }
}
