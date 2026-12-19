#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
struct Arc { int v,p,q; };
struct Mode {
 int n; vector<int> old; vector<Arc> arc;
 array<array<int,3>,48> target;
 vector<int> init;
};
struct Sig { array<uint64_t,3> m; auto operator<=>(const Sig&)const=default; };
struct Item { int x; vector<int> dead; };
using Bucket=array<array<map<Sig,Item>,3>,2>;

static Bucket enumerate(const Mode&M) {
 Bucket result;
 vector<int> v(1,-1);vector<char> base(M.n,0);
 for(int j:M.old)base[j]=1;
 for(int j=16;j<M.n;++j)if(!base[j])v.push_back(j);
 for(int x:v) {
   vector<char> use=base;if(x>=0)use[x]=1;
   vector<Arc> a;
   vector<vector<int>> inc(M.n);
   for(const auto&A:M.arc)if(use[A.v]&&use[A.p]&&use[A.q]){
     int s=a.size();a.push_back(A);inc[A.p].push_back(s);if(A.p!=A.q)inc[A.q].push_back(s);
   }
   vector<int> O;for(int z:M.old)if(z>=16)O.push_back(z);
   vector<char> ok(M.n),ready(M.n),need(a.size());vector<int> q(M.n);
   for(int s=-1;s<(int)O.size();++s)for(int t=-1;t<s;++t){
     // The empty-removal state is handled below, all others have one or two removed old values.
     int p=O[s];int b=t<0?-1:O[t];int removed=t<0?1:2;
     ok=use;ok[p]=0;if(b>=0)ok[b]=0;
     fill(ready.begin(),ready.end(),0);
     for(unsigned i=0;i<a.size();++i)need[i]=a[i].p==a[i].q?1:2;
     int k=0,h=16;for(int i=0;i<h;++i){q[i]=i;ready[i]=1;}
     while(k<h)for(int j:inc[q[k++]])if(!(--need[j])){int v0=a[j].v;if(ok[v0]&&!ready[v0]){ready[v0]=1;q[h++]=v0;}}
     Sig A{};bool legal=true;
     for(int i=0;i<48;++i){
       unsigned mask=0;for(int e=0;e<3;++e)if(ready[M.target[i][e]]){mask|=1u<<e;A.m[e]|=uint64_t(1)<<i;}
       if(!mask){legal=false;break;}
     }
     if(legal){vector<int> dead{p};if(b>=0)dead.push_back(b);result[x>=0][removed].try_emplace(A,Item{x,dead});}
   }
   fill(ready.begin(),ready.end(),0);
   for(unsigned i=0;i<a.size();++i)need[i]=a[i].p==a[i].q?1:2;
   int k=0,h=16;for(int i=0;i<h;++i){q[i]=i;ready[i]=1;}
   while(k<h)for(int j:inc[q[k++]])if(!(--need[j])){int v0=a[j].v;if(!ready[v0]){ready[v0]=1;q[h++]=v0;}}
   Sig A{};bool legal=true;
   for(int i=0;i<48;++i){
     unsigned mask=0;for(int e=0;e<3;++e)if(ready[M.target[i][e]]){mask|=1u<<e;A.m[e]|=uint64_t(1)<<i;}
     if(!mask){legal=false;break;}
   }
   if(legal)result[x>=0][0].try_emplace(A,Item{x,{}});
 }
 return result;
}
int main(){
 array<Mode,3>M;
 for(auto&u:M){
   int r,k;cin>>u.n>>r>>k;assert(k>=16);u.old.resize(k);u.arc.resize(r);
   for(int&i:u.old)cin>>i;for(auto&a:u.arc)cin>>a.v>>a.p>>a.q;
   for(auto&a:u.target)for(int&i:a)cin>>i;
 }
 array<Bucket,3>P;
 for(int i=0;i<3;++i)P[i]=enumerate(M[i]);
 for(int i=0;i<3;++i)for(int x=0;x<=1;++x)for(int r=0;r<=2;++r)cout<<"BUCKET "<<i<<" "<<x<<" "<<r<<" "<<P[i][x][r].size()<<"\n";
 uint64_t tests=0;constexpr uint64_t ALL=(uint64_t(1)<<48)-1;
 for(int loc=-1;loc<3;++loc)for(int a=0;a<=2;++a)for(int b=0;b<=2;++b)for(int c=0;c<=2;++c){
   if(a+b+c!=(loc<0?1:2))continue;
   for(const auto&[x,i]:P[0][loc==0][a])for(const auto&[y,j]:P[1][loc==1][b]){
     array<uint64_t,3> ok{0,0,0};
     for(int u=0;u<3;++u)for(int v=0;v<3;++v){int w=3-u-v;if(0<=w&&w<3)ok[w]|=x.m[u]&y.m[v];}
     if((ok[0]|ok[1]|ok[2])!=ALL)continue;
     for(const auto&[z,k]:P[2][loc==2][c]){
       ++tests;if(((ok[0]&z.m[0])|(ok[1]&z.m[1])|(ok[2]&z.m[2]))!=ALL)continue;
       cout<<"SOL "<<tests<<"\n";
       for(const Item*q:{&i,&j,&k}){cout<<q->x<<" "<<q->dead.size();for(int y0:q->dead)cout<<" "<<y0;cout<<"\n";}
       return 0;
     }
   }
 }
 cout<<"NONE "<<tests<<"\n";
}
