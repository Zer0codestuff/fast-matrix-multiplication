#include <array>
#include <algorithm>
#include <climits>

#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
using ll=long long;
using W=array<int,7>;
struct R{int a,b,g;};
int n,P;
ll price[23][256];
ll best=LLONG_MAX/4; int best_id=-1; W bestw;
vector<R> edges;
uint64_t nodes=0,sol=0;
ll score(W const&w){ ll s=0; for(auto z: edges){s+=price[z.g][w[z.a]+w[z.b]]; if(s>=best)break;}return s;}
void go(int pos,int rem,int maxv,W &w,int id){
  ++nodes;
  if(pos==7){++sol;ll z=score(w);if(z<best){best=z;best_id=id;bestw=w;}return;}
  int lower=max(1,(rem+(7-pos)-1)/(7-pos)),upper=min(maxv,rem-(6-pos));
  if(upper<lower)return;
  // Widths closest to equal first. Every other member of the search remains eligible.
  for(int x=lower; x<=upper; ++x){
    w[pos]=x;
    int rr=rem-x;
    for(int j=pos+1;j<7;++j)w[j]=max(1,(rr-(j-pos-1)*x+(7-j)-1)/(7-j));
    if(score(w)<best)go(pos+1,rr,x,w,id);
  }
}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int basis,priority,cap;ll ctl, ctl0; cin>>n>>P>>cap>>ctl>>ctl0; for(int i=0;i<23;i++)for(int j=0;j<=2*n;j++)cin>>price[i][j];
  vector<array<array<int,2>,23>> profiles(P); vector<int> kinds(P);
  for(int h=0;h<P;h++){cin>>kinds[h];for(auto &u:profiles[h])cin>>u[0]>>u[1];}
  for(int mode=0;mode<2;mode++) {
    best=mode==0?ctl:ctl0;best_id=-1;bestw={};nodes=sol=0;
    for(int h=0;h<P;h++){
      if(kinds[h]!=mode)continue;
      edges.clear();for(int i=0;i<23;i++)edges.push_back({profiles[h][i][0],profiles[h][i][1],i});
      sort(edges.begin(),edges.end(),[](R a,R b){return min(a.a,a.b)<min(b.a,b.b);});
      W w;go(0,n,min(n,cap),w,h);
    }
    cout<<mode<<" "<<best<<" "<<best_id<<" "<<nodes<<" "<<sol;for(auto v:bestw)cout<<" "<<v;cout<<"\n";
  }
}
