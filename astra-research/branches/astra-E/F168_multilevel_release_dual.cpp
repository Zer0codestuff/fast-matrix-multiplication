#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
using namespace std;
using ll=long long;
constexpr int d=7,N=82,cap=96;
array<int,d> w, bestw{};
ll P[247];
int U[d+1]={0,0,0,13,17,21,24,27},Y[d+1]={0,8,14,20,26,31,37,45};
ll best=1LL<<55; int bl=0;
array<uint64_t,8> counts{},under{};
array<ll,8> floors;
uint64_t cases=0;
bool seen[247];
ll evaluate(){
  int nlev=1;for(int j=1;j<d;j++)nlev+=w[j]!=w[j-1];counts[nlev]++;
  if(nlev<3)return 1LL<<55;
  ll s=0;for(int j=0;j<d;j++)s+=ll(Y[j+1])*(w[j]-(j+1<d?w[j+1]:0));
  vector<int> L;fill(seen,seen+247,false);for(int i=0;i<d;i++)for(int j=i;j<d;j++)for(int k=j;k<d;k++){int a=w[i]+w[j]+w[k];if(a<=cap&&!seen[a]){seen[a]=true;L.push_back(a);}}
  if(L.empty())return 1LL<<55;
  ll loc=-1;int alpha0=0;
  for(int alpha=0;alpha<=144;alpha++){
    ll beta=1LL<<54;for(int p:L)beta=min(beta,P[p]-ll(alpha)*p);
    ll u=1LL<<54,z=0;
    for(int k=0;k<d;k++){
        u=min(u,P[w[k]]-ll(alpha)*w[k]);z+=ll(U[k+1]-U[k])*u;
    }
    ll g=6*beta+ll(alpha)*s+z;
    if(g>loc){loc=g;alpha0=alpha;}
  }
  ++cases;if(loc<44753)++under[nlev];if(loc<floors[nlev])floors[nlev]=loc;
  if(loc<best){best=loc;bestw=w;bl=alpha0;}
  return loc;
}
void rec(int p,int total,int all){
  if(p==d){assert(total==0);evaluate();return;}
  for(int a=(total+d-p-1)/(d-p);a<=min(all,total);a++){w[p]=a;rec(p+1,total-a,a);}
}
int main(){for(int i=0;i<=cap;i++)cin>>P[i];
 floors.fill(1LL<<55);rec(0,N,N);
 cout<<best<<" "<<bl<<" "<<cases;for(int a:bestw)cout<<" "<<a;cout<<"\n";
 for(int i=1;i<=7;i++)cout<<i<<" "<<counts[i]<<" "<<under[i]<<" "<<floors[i]<<"\n";
}
