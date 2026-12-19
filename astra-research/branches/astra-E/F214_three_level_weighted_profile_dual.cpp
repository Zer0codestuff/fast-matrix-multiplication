#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using ll=long long;
constexpr int d=7,N=82,cap=96,W=44753;
array<int,d>w,bestw{};
ll P[3*N+1];
int U[d+1]={0,5,9,13,17,21,24,27},Y[d+1]={0,8,14,20,26,31,37,45};
vector<pair<int,int>> R[6];
ll best=1LL<<55;
array<uint64_t,8> counts{},under{},unrefined{};
array<ll,8> floors,oldfloors;
uint64_t total=0,moved=0,iter=0;
array<array<int,3>,84> triples;
array<ll,84> triplep;
array<ll,7> singlep;
struct Z {ll value; array<int,6> s,t;};
ll evaluate(const Z& z){
  array<int,7> S{},T{};
  ll v=0;
  for(int j=5;j>=0;j--){
     S[j]=S[j+1]+z.s[j];T[j]=T[j+1]+z.t[j];
     int b=1000000000;for(auto [s,t]:R[j])b=min(b,z.s[j]*s+z.t[j]*(z.t[j]>=0?t:18));
     v+=b;
  }
  ll b=1LL<<52;
  for(int i=0;i<84;i++){
      const auto [x,y,z]=triples[i];
      b=min(b,triplep[i]-T[x]-T[y]-T[z]);
  }
  ll u=1LL<<52;
  for(int j=0;j<7;j++)u=min(u,singlep[j]-S[j]);
  return v+27*u+6*b;
}
void pivot(Z& z,int j,bool triple){
  auto& v=triple?z.t:z.s;const int cap_search=512;int old=v[j];int L=-cap_search,R=cap_search;
  while(L<R){int m=L+(R-L)/2;v[j]=m;ll l=evaluate(z);
     v[j]=m+1;ll h=evaluate(z);if(h>l)L=m+1;else R=m;
  }
  v[j]=L;ll h=evaluate(z);
  if(h>z.value){z.value=h;iter++;}else v[j]=old;
}
ll check(){
  int nlev=1;for(int j=1;j<d;j++)nlev+=w[j]!=w[j-1];counts[nlev]++;
  if(nlev<3||nlev>3)return 1LL<<55;
  for(int i=0;i<84;i++){const auto [x,y,z]=triples[i];triplep[i]=P[w[x]+w[y]+w[z]];}
  for(int j=0;j<7;j++)singlep[j]=P[w[j]];
  Z z{-1,{},{}};
  const auto along=[&](int a){
    Z q{};for(int j=0;j<6;j++)q.s[j]=q.t[j]=a*(w[j]-w[j+1]);
    q.value=evaluate(q);return q;
  };
  int a=0,b=144;
  while(a<b){int m=(a+b)/2;if(along(m+1).value>along(m).value)a=m+1;else b=m;}
  z=along(a);
  ll old=z.value;oldfloors[nlev]=min(oldfloors[nlev],old);
  if(z.value<W){
    unrefined[nlev]++;
    for(int k=0;k<8 && z.value<W;k++){
      ll prev=z.value;
      for(int q=0;q<6;q++){int j=k%2==0?q:5-q;pivot(z,j,false);pivot(z,j,true);}
      if(z.value==prev)break;
    }
  }
  total++;if(z.value>old)moved++;if(z.value<W)under[nlev]++;
  floors[nlev]=min(floors[nlev],z.value);
  if(z.value<best){best=z.value;bestw=w;}
  return z.value;
}
void rec(int p,int total,int all){
  if(p==d){assert(total==0);check();return;}
  for(int a=(total+d-p-1)/(d-p);a<=min(all,total);a++){w[p]=a;rec(p+1,total-a,a);}
}
int main(){for(int i=0;i<=cap;i++)cin>>P[i];
 assert(P[0]==0&&P[1]>0&&P[cap]>P[1]);for(int i=cap+1;i<=3*N;i++)P[i]=1000000000;
 for(int j=0;j<6;j++){int n;cin>>n;assert(n>0&&n<=28);for(int i=0;i<n;i++){int s,t;cin>>s>>t;assert(U[j+1]<=s&&s<=27&&0<=t&&t<=18&&s+t>=Y[j+1]);R[j].push_back({s,t});}}
 int ix=0;for(int i=0;i<7;i++)for(int j=i;j<7;j++)for(int k=j;k<7;k++)triples[ix++]={i,j,k};assert(ix==84);
 floors.fill(1LL<<55);oldfloors.fill(1LL<<55);rec(0,N,N);
 cout<<best<<" "<<total<<" "<<moved<<" "<<iter;for(int a:bestw)cout<<" "<<a;cout<<"\n";
 for(int i=1;i<=7;i++)cout<<i<<" "<<counts[i]<<" "<<unrefined[i]<<" "<<under[i]<<" "<<oldfloors[i]<<" "<<floors[i]<<"\n";
}
