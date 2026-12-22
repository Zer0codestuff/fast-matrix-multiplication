#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <map>
#include <cstdint>
#include <cassert>
using namespace std;
using U=uint64_t;
struct T { U nz=0,neg=0;
 bool operator<(T y)const {return nz==y.nz?neg<y.neg:nz<y.nz;}
 bool operator==(T y)const{return nz==y.nz &&neg==y.neg;}
 T operator-()const{return {nz,nz^neg};}
 T operator+(T y)const{
  U together=nz&y.nz, same=together&~(neg^y.neg), only=nz^y.nz;
  return {only|same,((neg|y.neg)&only)|(same&~neg)};
 }
 T sign()const{
  assert(nz);return (neg>>(63-__builtin_clzll(nz)))&1?-*this:*this;
 }
};
struct Basis{
 array<T,64> u{}; vector<int> p;
 T reduce(T x)const{
  for(int j:p)if((x.nz>>j)&1)x=x+(((x.neg>>j)&1)?u[j]:-u[j]);
  return x;
 }
 bool put(T x){
  x=reduce(x);if(!x.nz)return false;
  x=x.sign();int j=63-__builtin_clzll(x.nz);u[j]=x;p.push_back(j);sort(p.rbegin(),p.rend());
  return true;
 }
};
vector<T> projective(int n){
 vector<T>S;
 for(unsigned x=1;x<(1U<<n);x++){
  U tail=x^(1U<<(31-__builtin_clz(x)));
  for(U y=tail;; y=(y-1)&tail){S.push_back({x,y});if(!y)break;}
 }
 return S;
}
struct Record {T x;int a,b;bool flip;
 bool operator<(const Record&y)const{return x<y.x;}
};
struct Fiber {int lo,hi;Basis D;};
int main(){
 int n,m,k;
 while(cin>>n>>m>>k){
  Basis W,N;for(int i=0;i<n;i++){U a,b;cin>>a>>b;W.put({a|b,b});}
  assert((int)W.p.size()==n);
  auto Uv=projective(m),Vv=projective(k);
  auto dyad=[&](int a,int b,bool flip){
   T u=Uv[a],v=Vv[b],w;
   for(int i=0;i<m;i++)if(u.nz>>i&1){
    T z=((u.neg>>i&1)!=flip)?-v:v;w.nz|=z.nz<<(k*i);w.neg|=z.neg<<(k*i);
   }
   return w;
  };
  vector<Record>P;P.reserve(Uv.size()*Vv.size());
  vector<Record>nat;
  for(int b=0;b<(int)Vv.size();b++){
   T v=Vv[b];vector<T>R(m);for(int i=0;i<m;i++)R[i]=W.reduce({v.nz<<(k*i),v.neg<<(k*i)});
   for(int a=0;a<(int)Uv.size();a++){
    T u=Uv[a],x;
    while(u.nz){int i=__builtin_ctzll(u.nz);x=x+((u.neg>>i&1)?-R[i]:R[i]);u.nz^=1ULL<<i;}
    if(x.nz){T y=x.sign();P.push_back({y,a,b,!(x==y)});}
    else nat.push_back({x,a,b,false});
   }
  }
  for(auto q:nat)N.put(dyad(q.a,q.b,q.flip));
  sort(P.begin(),P.end());
  map<T,Fiber> M;
  int flags=0,maxd=0;
  auto lift=[&](int p){return dyad(P[p].a,P[p].b,P[p].flip);};
  for(int i=0,j;i<(int)P.size();i=j){
   for(j=i+1;j<(int)P.size()&&P[i].x==P[j].x;j++){}
   ++flags;if(j==i+1)continue;
   Basis D;T root=lift(i);
   for(int q=i+1;q<j;q++)D.put(N.reduce(lift(q)+(-root)));
   if(D.p.empty())continue;
   maxd=max(maxd,int(D.p.size()));
   M.emplace(P[i].x,Fiber{i,j,D});
  }
  int need=n-N.p.size();
  assert(need>2 && maxd<need-2);
  int lines=0,pot=0,maxline=0,alive=0;map<int,int> covered,finalrank;
  for(auto i=M.begin();i!=M.end();++i)for(auto j=next(i);j!=M.end();++j){
   T x=i->first,y=j->first;
   array<T,4> ray{x,y,(x+y).sign(),(x+(-y)).sign()};
   sort(ray.begin(),ray.end());
   int num=0;bool canonical=true;Basis S;
   for(T v:ray){auto z=M.find(v);if(z==M.end())continue;
    if(num==0&&!(z->first==x))canonical=false;
    if(num==1&&!(z->first==y))canonical=false;
    ++num;for(int p:z->second.D.p)S.put(z->second.D.u[p]);
   }
   if(!canonical)continue;
   ++lines;maxline=max(maxline,(int)S.p.size());
   if((int)S.p.size()<need-2)continue;
   ++pot;Basis E=N;for(int p:S.p)E.put(S.u[p]);
   int howmany=0;
   for(T f:ray){
    auto p=lower_bound(P.begin(),P.end(),Record{f,0,0,false});
    if(p==P.end()||!(p->x==f))continue;
    ++howmany;E.put(lift(p-P.begin()));
   }
   ++covered[howmany]; ++finalrank[E.p.size()];
   if((int)E.p.size()==n+2)++alive;
  }
  cout<<Uv.size()*Vv.size()<<" "<<nat.size()<<" "<<N.p.size()<<" "<<flags<<" "<<M.size()<<" "<<maxd<<" "<<lines<<" "<<maxline<<" "<<pot<<" "<<alive<<'\n';
  for(auto [k,v]:covered)cout<<"occupancy "<<k<<" "<<v<<'\n';
  for(auto [k,v]:finalrank)cout<<"paired_rank "<<k<<" "<<v<<'\n';
 }
}
