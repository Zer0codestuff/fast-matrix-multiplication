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
ll best=1LL<<55;
array<uint64_t,8> counts{},under{},unrefined{};
array<ll,8>oldfloors;
array<ll,8> floors;
uint64_t total=0,moved=0,iter=0;
array<array<int,3>,84> triples;
array<ll,84> triplep;
array<ll,7> singlep;
struct Z {ll value; array<int,7> mu;};
ll evaluate(const array<int,7>& mu){
  array<int,8>S{};ll v=0;
  for(int j=6;j>=0;j--){S[j]=S[j+1]+mu[j];v+=ll(mu[j])*Y[j+1];}
  ll b=1LL<<52;
  for(int i=0;i<84;i++){
      const auto [x,y,z]=triples[i];
      b=min(b,triplep[i]-S[x]-S[y]-S[z]);
  }
  ll u=1LL<<52;
  for(int j=0;j<7;j++){
     u=min(u,singlep[j]-S[j]);
     v+=ll(U[j+1]-U[j])*u;
  }
  return v+6*b;
}
void pivot(Z& z,int j){
  // Objective exact integer and concave along each coord: compare adjacent values.
  const int cap_search=512;int old=z.mu[j];
  if(evaluate(z.mu)>=W)return;
  int L=0,R=cap_search;
  while(L<R){int m=(L+R)/2;z.mu[j]=m;ll l=evaluate(z.mu);
     z.mu[j]=m+1;ll h=evaluate(z.mu);if(h>l)L=m+1;else R=m;
  }
  z.mu[j]=L;ll h=evaluate(z.mu);
  if(h>z.value){z.value=h;iter++;}else z.mu[j]=old;
}
ll check(){
  int nlev=1;for(int j=1;j<d;j++)nlev+=w[j]!=w[j-1];counts[nlev]++;
  if(nlev<3)return 1LL<<55;
  for(int i=0;i<84;i++){const auto [x,y,z]=triples[i];triplep[i]=P[w[x]+w[y]+w[z]];}
  for(int j=0;j<7;j++)singlep[j]=P[w[j]];
  Z z{-1,{}};
  for(int a=0;a<=144;a++){
     array<int,7> mu;for(int j=0;j<7;j++)mu[j]=a*(w[j]-(j==6?0:w[j+1]));ll h=evaluate(mu);
     if(h>z.value)z={h,mu};
  }
  ll old=z.value;oldfloors[nlev]=min(oldfloors[nlev],old);
  if(z.value<W){
    unrefined[nlev]++;
    for(int k=0;k<8 && z.value<W;k++){
      ll prev=z.value;
      for(int q=0;q<7;q++){int j=k%2==0?q:6-q;pivot(z,j);}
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
 int ix=0;for(int i=0;i<7;i++)for(int j=i;j<7;j++)for(int k=j;k<7;k++)triples[ix++]={i,j,k};assert(ix==84);
 floors.fill(1LL<<55);oldfloors.fill(1LL<<55);rec(0,N,N);
 cout<<best<<" "<<total<<" "<<moved<<" "<<iter;for(int a:bestw)cout<<" "<<a;cout<<"\n";
 for(int i=1;i<=7;i++)cout<<i<<" "<<counts[i]<<" "<<unrefined[i]<<" "<<under[i]<<" "<<oldfloors[i]<<" "<<floors[i]<<"\n";
}
