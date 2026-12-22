// An exact covering certificate for minimum occupied leaf support.
#include <fstream>
#include <iostream>
#include <vector>
#include <array>
#include <set>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using K=uint64_t;
using X=unsigned __int128;
constexpr X A=(X(0x5555555555555555ULL)<<64)|0x5555555555555555ULL;
inline X tw(X z){return ((z&A)<<1)^((z&~A)>>1)^(z&~A);}
int m[4][4];
int p2(X z){return __builtin_parityll(K(z)^K(z>>64));}
int dot(X a,X b){X p=a&A,q=(a>>1)&A,s=b&A,t=(b>>1)&A,v=q&t;return p2((p&s)^v)|(p2((p&t)^(q&s)^v)<<1);}
int low(X z){return (K(z)?__builtin_ctzll(K(z)):64+__builtin_ctzll(K(z>>64)))/2;}
struct El{
 int n,rank=0;
 X g[64][4]{};
 El(int n):n(n){}
 void add(X z){
  while(z){int i=low(z),c=z>>(2*i)&3;
    if(g[i][c])z^=g[i][c];
    else{X p=tw(z),q=z^p;g[i][1]=c==1?z:c==2?q:p;g[i][2]=c==1?p:c==2?z:q;g[i][3]=c==1?q:c==2?p:z;rank++;return;}
  }
 }
 vector<X> kernel(){
  vector<X> W;
  for(int j=0;j<n;j++)if(!g[j][1]){
    X v=X(1)<<(2*j);
    for(int k=j-1;k>=0;k--)if(g[k][1])v|=X(dot(v,g[k][1]))<<(2*k);
    W.push_back(v);
  }
  assert(W.size()==size_t(n-rank));
  return W;
 }
};
vector<X> canon(const vector<X>&W,int n){
 El e(n);for(X w:W)e.add(w);assert(e.rank==W.size());
 vector<X> G;
 for(int k=n-1;k>=0;k--)if(e.g[k][1]){
   X v=e.g[k][1];
   for(X u:G){int j=low(u),q=v>>(2*j)&3;if(q==1)v^=u;if(q==2)v^=tw(u);if(q==3)v^=u^tw(u);}
   G.push_back(v);
 }
 return G;
}
array<vector<X>,48> constraints;
set<vector<X>> done;
int p0,limit;
uint64_t nodes=0;int maxDepth=0;
bool walk(vector<X> W,int depth){
 assert(W.size());
 W=canon(W,p0);
 if(!done.insert(W).second)return true;
 ++nodes;maxDepth=max(maxDepth,depth);
 if(nodes%100000==0)cerr<<"nodes "<<nodes<<" depth "<<depth<<endl;
 const int d=W.size();
 struct Child{int r,k;vector<X> N;};
 int forced=0,live=0;K active=0;
 vector<Child> C;
 for(int i=0;i<48;i++){
   El e(d);
   for(X r:constraints[i]){
    X b=0;
    for(int j=0;j<d;j++)b|=X(dot(W[j],r))<<(2*j);
    e.add(b);
    if(e.rank==d)break;
   }
   if(e.rank){live++;active|=K(1)<<i;}
   if(e.rank==d){forced++;if(forced>limit)return true;}
   else if(e.rank){
    vector<X> N;
    for(X z:e.kernel()){
     X b=0;
     for(int j=0;j<d;j++){int q=z>>(2*j)&3;if(q==1)b^=W[j];if(q==2)b^=tw(W[j]);if(q==3)b^=W[j]^tw(W[j]);}
     N.push_back(b);
    }
    C.push_back({e.rank,i,N});
   }
 }
 if(live<=limit){
   assert(live>=12&&live<=limit);cout<<"mask "<<active<<" dim "<<d<<endl;
   return true;
 }
 sort(C.begin(),C.end(),[](auto&x,auto&y){return x.r!=y.r?x.r>y.r:x.k<y.k;});
 int todo=limit+1-forced;
 assert(todo>0&&todo<=int(C.size()));
 for(int i=0;i<todo;i++)if(!walk(C[i].N,depth+1))return false;
 return true;
}
int main(int argc,char**argv){
 if(argc<3||argc>5)return 2;
 limit=atoi(argv[2]);
 ifstream f(argv[1]);
 for(int s=0;s<64;s++){
  int j,r,n;assert(f>>j>>r>>n&&j==s&&r+n==2208&&n<64);
  vector<array<K,69>> c(n);for(auto& x:c)for(auto& b:x)assert(f>>b);
  if(s<(argc>=4?atoi(argv[3]):0)||s>=(argc>=5?atoi(argv[4]):64))continue;
  if(!n){cout<<s<<" "<<n<<" "<<limit<<" 0 0 1"<<endl;continue;}
  p0=n;done.clear();nodes=maxDepth=0;
  for(int h=0;h<48;h++){
   El e(n);for(int a=0;a<46;a++){
    int j=46*h+a;X y=0;
    for(int i=0;i<n;i++)y|=X(c[i][j/32]>>(2*(j%32))&3)<<(2*i);
    e.add(y);
   }
   constraints[h].clear();for(int i=0;i<n;i++)if(e.g[i][1])constraints[h].push_back(e.g[i][1]);
  }
  vector<X> G(n);for(int i=0;i<n;i++)G[i]=X(1)<<(2*i);
  bool ok=walk(G,0);
  cout<<s<<" "<<n<<" "<<limit<<" "<<nodes<<" "<<maxDepth<<" "<<ok<<endl;
 }
}
