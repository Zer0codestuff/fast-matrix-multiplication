#include <array>
#include <algorithm>
#include <climits>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
using ll=long long;
using W=array<int,7>;
struct R{int a[3],g,m;};
int n,P;
ll price[256];
ll best=LLONG_MAX/4; int best_id=-1; W bestw;
vector<R> edges;
uint64_t nodes=0,sol=0;
ll score(W const&w){ ll s=0; for(auto z: edges){int t=w[z.a[0]];for(int a=1;a<z.m;a++)t+=w[z.a[a]];s+=price[t]*z.g; if(s>=best)break;}return s;}
void go(int pos,int rem,int maxv,W &w,int id){
  ++nodes;
  if(pos==7){assert(!rem);++sol;ll z=score(w);if(z<best){best=z;best_id=id;bestw=w;}return;}
  int lower=max(0,(rem+(7-pos)-1)/(7-pos)),upper=min(maxv,rem);
  if(upper<lower)return;
  for(int x=lower; x<=upper; ++x){
    w[pos]=x;
    int rr=rem-x;
    for(int j=pos+1;j<7;++j)w[j]=max(0,(rr-(j-pos-1)*x+(7-j)-1)/(7-j));
    if(score(w)<best)go(pos+1,rr,x,w,id);
  }
}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);ll ctl;
 cin>>n>>P>>ctl;for(int j=0;j<=3*n;j++)cin>>price[j];
 best=ctl;bestw={};
 for(int h=0;h<P;h++){
   int m;cin>>m;edges.resize(m);
   for(auto &e:edges){cin>>e.m>>e.g;assert(e.m>0&&e.m<=3);for(int j=0;j<e.m;j++)cin>>e.a[j];}
   W w;go(0,n,n,w,h);
 }
 cout<<best<<" "<<best_id<<" "<<nodes<<" "<<sol;for(auto v:bestw)cout<<" "<<v;cout<<"\n";
}
