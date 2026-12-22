#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using K=array<uint64_t,4>;
using V=array<int8_t,64>;
bool code(const V& A,K& C){
 C={};for(int i=0;i<64;++i){int u=A[i];if(u<-3||u>3)return false;C[i/16]|=uint64_t(u+3)<<((i%16)*4);}return true;
}
int main(){
 int d;cin>>d;assert(d>0&&d<=500);
 vector<V>A(d);V T;
 for(auto&v:A) for(auto&x:v){int z;cin>>z;assert(z>=-1&&z<=1);x=z;}
 for(auto&x:T){int z;cin>>z;assert(z>=-3&&z<=3);x=z;}
 vector<K> S;
 for(int i=0;i<d;++i)for(int j=i;j<d;++j)for(int k=j;k<d;++k){
  V B;for(int u=0;u<64;++u)B[u]=A[i][u]+A[j][u]+A[k][u];K C;assert(code(B,C));S.push_back(C);
 }
 sort(S.begin(),S.end());auto n=S.size();S.erase(unique(S.begin(),S.end()),S.end());
 long long hit=0,eligible=0;
 for(int i=0;i<d;++i)for(int j=i;j<d;++j)for(int k=j;k<d;++k){
  V B;for(int u=0;u<64;++u)B[u]=T[u]-A[i][u]-A[j][u]-A[k][u];K C;
  if(code(B,C)){++eligible;if(binary_search(S.begin(),S.end(),C))++hit;}
 }
 cout<<d<<" "<<n<<" "<<S.size()<<" "<<eligible<<" "<<hit<<"\n";
}
