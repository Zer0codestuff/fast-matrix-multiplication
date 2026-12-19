#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct Spec{int K;vector<uint32_t> circuits;};
int main(int argc,char **argv){
 if(argc!=2)return 2;
 array<Spec,256>Z;
 ifstream C(argv[1]);int F,K,m;
 while(C>>F>>K>>m){
  vector<int> h(K);for(int &x:h)C>>x;Z[F].K=K;
  for(int j=0;j<m;j++){
   uint32_t mask;C>>mask;int used=0;bool overlap=false;
   for(uint32_t q=mask;q;q&=q-1){int v=h[__builtin_ctz(q)];overlap|=bool(used&v);used|=v;}
   if(overlap)Z[F].circuits.push_back(mask);
  }
 }
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int l,n,base;
 while(cin>>l>>F>>base){
  auto&c=Z[F];array<int,27> price;uint32_t eligible=0;
  for(int i=0;i<c.K;i++){cin>>price[i];if(price[i]<base)eligible|=1u<<i;}
  uint32_t chosen=0;int best=base;
  for(uint32_t u:c.circuits)if((u&eligible)==u){
   int v=0;for(uint32_t x=u;x&&v<best;x&=x-1)v+=price[__builtin_ctz(x)];
   if(v<best){best=v;chosen=u;}
  }
  if(chosen)cout<<l<<" "<<base<<" "<<best<<" "<<chosen<<"\n";
 }
}
