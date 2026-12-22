#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct X{
 U a=0,b=0;
 bool operator==(const X&o)const{return a==o.a&&b==o.b;}
 bool operator<(const X&o)const{return a==o.a?b<o.b:a<o.a;}
 explicit operator bool()const{return a|b;}
 int top()const{assert(a|b);return 63-__builtin_clzll(a|b);}
 X neg()const{return {b,a};}
 X norm()const{return b>>top()&1?neg():*this;}
 X scl(int s)const{return s==1?*this:s==2?neg():X{};}
 X operator+(const X&y)const{
  U c=~(a|b),d=~(y.a|y.b);
  return {(a&d)|(y.a&c)|(b&y.b),(b&d)|(y.b&c)|(a&y.a)};
 }
};
struct W{
 array<X,5>v{};
 int top()const{for(int j=4;j>=0;j--)if(v[j])return 64*j+v[j].top();return -1;}
 void set(int j,int n){if(n==1)v[j>>6].a^=1ULL<<(j&63);else if(n==2)v[j>>6].b^=1ULL<<(j&63);}
 int at(int j)const{return (v[j>>6].a>>(j&63)&1)+2*(v[j>>6].b>>(j&63)&1);}
 W scl(int c)const{W z;for(int i=0;i<5;i++)z.v[i]=v[i].scl(c);return z;}
 W add(W w,int top)const{W z;for(int j=0;j<=top/64;j++)z.v[j]=v[j]+w.v[j];return z;}
};
using T=array<X,3>;using S=vector<T>;
bool nz(T u){return u[0]&&u[1]&&u[2];}
T norm(T u){
 if(!nz(u))return {};
 for(int j=0;j<2;j++)if(u[j].b>>u[j].top()&1){u[j]=u[j].neg();u[2]=u[2].neg();}
 return u;
}
W dyad(X u,X v,int k){
 W z;U p=u.a|u.b;
 while(p){
  int i=__builtin_ctzll(p);p^=1ULL<<i;
  X w=(u.b>>i&1)?v.neg():v;
  int b=i*k,j=b>>6,s=b&63;
  z.v[j].a|=w.a<<s;z.v[j].b|=w.b<<s;
  if(s+k>64){z.v[j+1].a|=w.a>>(64-s);z.v[j+1].b|=w.b>>(64-s);}
 }
 return z;
}
S comp(const S&s,int h,const array<int,3>&d){
 assert(s.size()<63);
 int a=(h+1)%3,b=(h+2)%3,k=d[b];
 array<W,320>P;array<X,320>C;array<bool,320>has{};S T;
 for(auto u:s){
  W z=dyad(u[a],u[b],k);X t{};bool keep=false;
  for(int j=z.top();j>=0;j=z.top()){
   int s0=z.at(j);
   if(!has[j]){
    has[j]=true;P[j]=z.scl(s0);C[j]=(t+X{1ULL<<T.size(),0}).scl(s0);
    T.push_back(u);keep=true;break;
   }
   z=z.add(P[j].scl(3-s0),j);
   t=t+C[j].scl(3-s0);
  }
  if(!keep){
   X r=t.neg();
   for(U q=r.a;q;q&=q-1){int i=__builtin_ctzll(q);T[i][h]=T[i][h]+u[h];}
   for(U q=r.b;q;q&=q-1){int i=__builtin_ctzll(q);T[i][h]=T[i][h]+u[h].neg();}
  }
 }
 T.erase(remove_if(T.begin(),T.end(),[](auto u){return !nz(u);}),T.end());
 return T;
}
void reduce(S&s,const array<int,3>&d,int start){
 s.erase(remove_if(s.begin(),s.end(),[](auto u){return !nz(u);}),s.end());
 while(true){
  S t=s;
  for(int b=0;b<3;b++){S z=comp(s,(b+start)%3,d);if(z.size()<t.size())t=std::move(z);}
  if(t.size()==s.size())break;
  s=std::move(t);
 }
 for(auto &t:s)t=norm(t);sort(s.begin(),s.end());
}
void flip(S&s,int i,int j,int h,int c){
 int a=(h+1)%3,b=(h+2)%3;
 if(!(s[i][h]==s[j][h])){assert(s[i][h]==s[j][h].neg());s[j][h]=s[j][h].neg();s[j][b]=s[j][b].neg();}
 s[i][a]=s[i][a]+s[j][a].scl(c);s[j][b]=s[j][b]+s[i][b].scl(3-c);
}
using U=uint64_t;
U sig(const S&s){U h=0x9e3779b97f4a7c15ULL;for(auto u:s)for(auto x:u)for(U p:{x.a,x.b}){
 h^=p+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);h=(h<<17)|(h>>47);
}return h;}
struct Job{array<int,3>d;S initial;};
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int seconds=atoi(argv[2]),extra=atoi(argv[3]);U seed=strtoull(argv[4],nullptr,10);
 ifstream in(argv[1]);int J;in>>J;vector<Job>A(J);
 for(auto &p:A){int n;in>>n>>p.d[0]>>p.d[1]>>p.d[2];p.initial.resize(n);
  for(T&u:p.initial)for(X&x:u)in>>x.a>>x.b;
  assert(in);
 }
 mt19937_64 g(seed);auto t0=chrono::steady_clock::now();
 auto time=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<vector<S>>P(J);vector<U>V(J),N(J),M(J);
 while(time()<seconds){
  int j=g()%J;auto &p=A[j];auto &Q=P[j];int n=p.initial.size();
  S s=Q.empty()||g()%5==0?p.initial:Q[g()%Q.size()];
  unordered_set<U>Seen;
  for(int e=0;e<140;e++){
   ++V[j];vector<array<int,3>>B;
   for(int a=0;a<(int)s.size();a++)for(int b=a+1;b<(int)s.size();b++)
    for(int h=0;h<3;h++)if(s[a][h].norm()==s[b][h].norm())B.push_back({a,b,h});
   bool grow=B.empty()||(s.size()<size_t(n+extra)&&g()%7==0);
   if(grow&&s.size()>=size_t(n+extra))break;
   S u=s;
   if(grow){
    int i=g()%s.size(),j=g()%s.size(),h=g()%3;
    if(i==j||s[i][h].norm()==s[j][h].norm())continue;
    int c=1+g()%2;T v=s[i];
    v[h]=s[j][h].scl(c);u[i][h]=u[i][h]+v[h].neg();
    u.push_back(v);flip(u,u.size()-1,j,h,1+g()%2);
   }else{
    auto a=B[g()%B.size()];flip(u,a[0],a[1],a[2],1+g()%2);
   }
   reduce(u,p.d,g()%3);
   if(!Seen.insert(sig(u)).second)continue;
   ++N[j];
   if(u.size()<size_t(n)){
    cout<<"CANDIDATE "<<j<<" "<<u.size()<<'\n';
    for(T t:u){for(X x:t)cout<<x.a<<" "<<x.b<<" ";cout<<'\n';}
    return 0;
   }
   if(u.size()==size_t(n)){
    ++M[j];if(Q.size()<128)Q.push_back(u);else if(g()%3==0)Q[g()%Q.size()]=u;
   }
   if(u.size()<=s.size()||grow||g()%18==0)s=std::move(u);
  }
 }
 for(int j=0;j<J;j++)cout<<"BUDGET_COMPLETE "<<j<<" "<<V[j]<<" "<<N[j]<<" "<<M[j]<<'\n';
}
