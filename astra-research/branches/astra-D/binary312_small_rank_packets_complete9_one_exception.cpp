#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_set>
#include <unordered_map>
using namespace std;
using u=uint64_t;
struct X{int k;u w[5]{};u sums[3]{};};
using T=array<u,3>;
struct lin{
 u R[9]{};int m[9]{},r=0,dep=0;
 void add(u x,int f){for(int j=0;j<r&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1){x^=R[j];f^=m[j];}
  if(x){R[r]=x;m[r]=f;r++;}else dep|=f;}
};
struct hash9{
 size_t operator()(const array<int,9>& t)const{u h=0x9e3779b97f4a7c15ull;for(int x:t)h^=(x+h*0x2036a68cb59663bfULL)<<1;return h;}
};
int main(){
 int n;cin>>n;vector<T>V(n);
 for(T&t:V)for(u& x:t)cin>>x;
 vector<X>W[3];unordered_map<u,vector<pair<int,int>>> G[3];
 for(int h=0;h<3;h++){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
   if(V[i][h]==V[j][h])G[h][V[i][h]].emplace_back(i,j);
  int m;cin>>m;while(m--){
   X x;cin>>x.k;for(int j=0;j<x.k;j++){
    int i;cin>>i;x.w[i>>6]|=1ull<<(i&63);
    for(int h0=0;h0<3;h0++)x.sums[h0]^=V[i][h0];
   }
   W[h].push_back(x);
  }
 }
 unordered_set<array<int,9>,hash9>S;
 for(int h=0;h<3;h++){
   int a=(h+1)%3,b=(h+2)%3;size_t valid=0,cand=0;
   for(const auto&A:W[a])for(const auto&B:W[b]){
      int s=A.k+B.k-9;if(s<0)continue;
      int k=0,i0=-1;
      for(int q=0;q<5;q++){
         u x=A.w[q]&B.w[q];
         if(x){k+=__builtin_popcountll(x);i0=64*q+__builtin_ctzll(x);if(k>s)break;}
      }
      if(k!=s)continue;
      u y=A.sums[h]^B.sums[h]^(k?V[i0][h]:0);
      auto z=G[h].find(y);if(z==G[h].end())continue;
      auto contains=[&](int i){return (A.w[i>>6]|B.w[i>>6])>>(i&63)&1;};
      bool good=false;for(auto [i,j]:z->second)if(contains(i)&&contains(j)){good=true;break;}
      if(!good)continue;
      array<int,9>Q{};int e=0;
      for(int q=0;q<5;q++)for(u x=A.w[q]|B.w[q];x;x^=x&-x)Q[e++]=64*q+__builtin_ctzll(x);
      if(e!=9)abort();
      cand++;
      lin L[3];bool ok=true;
      for(int h0=0;h0<3;h0++){
         for(int q=0;q<9;q++)L[h0].add(V[Q[q]][h0],1<<q);
         if(L[h0].r>7){ok=false;break;}
      }
      if(!ok)continue;
      for(int q=0;q<9;q++)if((!(L[0].dep>>q&1))+(!(L[1].dep>>q&1))+(!(L[2].dep>>q&1))>=2){ok=false;break;}
      if(!ok||!S.insert(Q).second)continue;
      valid++;for(int q:Q)cout<<q<<' ';cout<<'\n';
   }
   cerr<<"axis "<<h<<" bases "<<W[a].size()<<' '<<W[b].size()<<" xor/filter "<<cand<<" added "<<valid<<" total "<<S.size()<<endl;
 }
}
