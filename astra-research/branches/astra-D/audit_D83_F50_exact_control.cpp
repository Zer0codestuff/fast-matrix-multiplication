#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <limits>
using namespace std;
struct W{int l,h;array<int,34>x;};
struct G{int a;vector<int>v;};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);int N,R,L[3],g,s;
 if(!(cin>>N>>R>>L[0]>>L[1]>>L[2]>>g>>s)||R!=34)return 1;
 int k=N+1;vector<int>P(k*k*k,-1);auto id=[&](int a,int b,int c){if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);return (a*k+b)*k+c;};
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++)cin>>P[id(a,b,c)];
 vector<W>X[3];for(int j=0;j<3;j++){X[j].resize(L[j]);for(auto& x:X[j]){cin>>x.l>>x.h;for(auto&v:x.x){cin>>v;v=(v?x.h:x.l);}}}
 vector<G>G0(g);for(auto&z:G0){int n;cin>>z.a>>n;z.v.resize(n);for(int&v:z.v)cin>>v;}
 vector<vector<vector<int>>>S(s);for(auto&z:S){int n;cin>>n;z.resize(n);for(auto&w:z){cin>>n;w.resize(n);for(int&i:w)cin>>i;}}
 int best=numeric_limits<int>::max(),pos[3]={};vector<int>R0,B;array<int,34>q{};vector<int>gain(g);
 for(int i=0;i<L[0];i++)for(int j=0;j<L[1];j++)for(int h=0;h<L[2];h++){
   const array<int,34>* V[3]={&X[0][i].x,&X[1][j].x,&X[2][h].x};int st=0;
   for(int z=0;z<R;z++)st+=q[z]=P[id((*V[0])[z],(*V[1])[z],(*V[2])[z])];
   for(int z=0;z<g;z++){
      auto&u=G0[z];int d[3]={},t=0;
      for(int w:u.v){t+=q[w];for(int c=0;c<3;c++){int n=(*V[c])[w];d[c]=(c==u.a?d[c]+n:max(d[c],n));}}
      gain[z]=(max({d[0],d[1],d[2]})<=N ? t-P[id(d[0],d[1],d[2])] : -10000000);
   }
   B.clear();
   for(auto&z:S){int bs=0;const vector<int>*P0=nullptr;for(auto&w:z){int v=0;for(int u:w)v+=gain[u];if(v>bs){bs=v;P0=&w;}}
     st-=bs;if(P0)B.insert(B.end(),P0->begin(),P0->end());
   }
   if(st<best){best=st;pos[0]=i;pos[1]=j;pos[2]=h;R0=B;}
 }
 cout<<best<<" "<<pos[0]<<" "<<pos[1]<<" "<<pos[2];for(int v:R0)cout<<" "<<v;cout<<"\n";
}
