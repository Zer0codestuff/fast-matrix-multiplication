#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char **argv){
 if(argc!=2)return 2;
 array<vector<array<int,8>>,256>Z;
 ifstream C(argv[1]);int F,K;
 while(C>>F>>K){auto &V=Z[F];V.resize(K);for(auto &h:V)for(int &x:h)C>>x;}
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int l,n,base;
 while(cin>>l>>F>>base){
  auto&c=Z[F];array<int,8> price;
  for(int &x:price)cin>>x;
  int chosen=-1,best=base,j=0;
  for(auto &P:c){
   int v=0;for(int a=0;a<8;++a)v+=price[a]*P[a];
   if(v<best){best=v;chosen=j;}++j;
  }
  if(chosen>=0)cout<<l<<" "<<base<<" "<<best<<" "<<chosen<<"\n";
 }
}
