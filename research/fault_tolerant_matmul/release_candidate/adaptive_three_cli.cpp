#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using Z=int64_t;using U=uint64_t;using I=__int128_t;using J=__uint128_t;
constexpr U P=(1ULL<<61)-1;
U md(I x){x%=P;return x<0?x+P:x;}
U mul(U x,U y){J z=J(x)*y;U a=(z&P)+(z>>61);return a>=P?a-P:a;}
U add(U x,U y){U a=x+y;return a>=P?a-P:a;}
U sub(U x,U y){return x>=y?x-y:P+x-y;}
U inv(U x){U a=1;for(U e=P-2;e;e>>=1,x=mul(x,x))if(e&1)a=mul(a,x);return a;}
using V=array<U,3>;
using O=array<U,63>;
using S=array<uint16_t,3>;
V cross(V a,V b){return {sub(mul(a[1],b[2]),mul(a[2],b[1])),sub(mul(a[2],b[0]),mul(a[0],b[2])),sub(mul(a[0],b[1]),mul(a[1],b[0]))};}
U dot(V a,V b){return add(add(mul(a[0],b[0]),mul(a[1],b[1])),mul(a[2],b[2]));}
struct Row{U key;V c;S s;uint16_t size;};
struct Final{O out;vector<S>edges;int k;};
int main(int argc,char**argv){
 if(argc!=2)return 2;ifstream pin(argv[1]);int n;pin>>n;
 vector<V>C(n);vector<int>w(n);vector<array<int,63>>Q(n);
 for(int i=0;i<n;i++){for(U&c:C[i]){Z x;pin>>x;c=md(x);}U h;pin>>h>>w[i];for(int&r:Q[i])pin>>r;for(int z=0;z<3;z++){int unused;pin>>unused;}}
 assert(n==286); V s;for(U&x:s)cin>>x;assert(s[0]||s[1]||s[2]);
 vector<V>prod(n*n);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)prod[i*n+j]=cross(C[i],C[j]);
 vector<Row> pool;pool.reserve(n*(n-1)*(n-2)/6);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
   U d=dot(C[i],prod[j*n+k]);if(!d)continue;U id=inv(d);
   V h{mul(dot(s,prod[j*n+k]),id),mul(sub(0,dot(s,prod[i*n+k])),id),mul(dot(s,prod[i*n+j]),id)};
   array<int,3> cc{i,j,k};Row r{};r.s.fill(n);
   for(int a=0;a<3;a++)if(h[a]){r.s[r.size]=cc[a];r.c[r.size++]=h[a];}
   // Every independent one- or two-column support extends to a prefix basis.
   // Duplicate short representations are harmless and removed at each leaf.
   assert(r.size);pool.push_back(r);
 }
 auto expand=[&](const Row&r){
    O y{};for(int i=0;i<r.size;i++){const auto&u=Q[r.s[i]];for(int k=0;k<63;k++)if(u[k])y[k]=(u[k]==1?add(y[k],r.c[i]):sub(y[k],r.c[i]));}return y;
 };
 U lam=2;int64_t same=0;
 for(;lam<P;lam++){
    same=0;vector<U> proj(n);O powers{};powers[0]=1;for(int z=1;z<63;z++)powers[z]=mul(powers[z-1],lam);
    for(int i=0;i<n;i++)for(int z=0;z<63;z++)if(Q[i][z])proj[i]=Q[i][z]==1?add(proj[i],powers[z]):sub(proj[i],powers[z]);
    for(auto&r:pool){r.key=0;for(int i=0;i<r.size;i++)r.key=add(r.key,mul(r.c[i],proj[r.s[i]]));}
    sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.key<b.key;});
    bool ok=true;
    for(int a=0,b;a<int(pool.size());a=b){
      b=a+1;while(b<int(pool.size())&&pool[b].key==pool[a].key)b++;
      if(b==a+1)continue;
      O v=expand(pool[a]);for(int i=a+1;i<b;i++){same++;if(expand(pool[i])!=v){ok=false;break;}}
      if(!ok)break;
    }
    if(ok)break;
 }
 assert(lam<P);cout<<lam<<" "<<pool.size()<<" "<<same<<endl;
 U u,v;cin>>u>>v;vector<Final> finals;
 for(int a=0,b;a<int(pool.size());a=b){b=a+1;while(b<int(pool.size())&&pool[b].key==pool[a].key)b++;
    int cap=3-(pool[a].key!=u)-(pool[a].key!=v);int k=4;
    for(int j=a;j<b;j++)if(pool[j].size<=cap)k=min(k,int(pool[j].size));
    if(k==4)continue;assert(k<=cap);
    Final f{expand(pool[a]),{},k};for(int j=a;j<b;j++)if(pool[j].size<=cap)f.edges.push_back(pool[j].s);
    sort(f.edges.begin(),f.edges.end());f.edges.erase(unique(f.edges.begin(),f.edges.end()),f.edges.end());
    finals.push_back(f);
 }
 assert(finals.size()==1||finals.size()==2);
 if(finals.size()>1){
    assert(finals[0].k+finals[1].k==4);
    for(auto&a:finals[0].edges)for(auto&b:finals[1].edges)for(auto x:a)for(auto y:b)assert(x==n||x!=y);
 }
 auto cover=[&](auto &self,const vector<S>&edges,int i,int budget,vector<int>&put)->bool{
     while(i<int(edges.size())&&any_of(put.begin(),put.end(),[&](int z){return find(edges[i].begin(),edges[i].end(),z)!=edges[i].end();}))i++;
     if(i==int(edges.size()))return true;
     if(!budget)return false;
     for(int z:edges[i])if(z<283&&w[z]<=budget){put.push_back(z);if(self(self,edges,i,budget-w[z],put))return true;put.pop_back();}
     return false;
 };
 if(finals.size()==1){cout<<"1 0 0"<<endl;for(U z:finals[0].out)cout<<z<<" ";cout<<endl;return 0;}
 vector<int> chosen;int which=-1,k=-1;
 for(k=1;k<=4&&which<0;k++)for(int j=0;j<2;j++)if(cover(cover,finals[j].edges,0,k,chosen)){which=j;break;}
 assert(which>=0);cout<<"2 "<<k-1<<" "<<which<<endl;
 for(auto&f:finals){for(U q:f.out)cout<<q<<" ";cout<<endl;}
 for(int j:chosen)cout<<j<<" ";cout<<endl;
}
