#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
int main(){
 int n;std::cin>>n;assert(n==299);std::vector<int>H(n);
 for(int &i:H)std::cin>>i;
 std::array<std::vector<std::vector<int>>,3>Z;
 for(auto&F:Z){int n;std::cin>>n;F.resize(n);for(auto&c:F){int h;std::cin>>h;c.resize(h);for(int&v:c)std::cin>>v;}}
 std::set<std::vector<int>>U;
 for(int i=0;i<3;++i)for(int j=i+1;j<3;++j)for(auto&A:Z[i])for(auto&B:Z[j]){
  if(A.size()+B.size()>8)continue;
  std::array<int,8>C{};auto e=std::set_union(A.begin(),A.end(),B.begin(),B.end(),C.begin());int n=e-C.begin();
  if(n<=4)U.emplace(C.begin(),e);
 }
 std::set<std::array<int,4>>V;
 for(auto&A:U){
  std::array<int,4>C{};std::copy(A.begin(),A.end(),C.begin());
  std::function<void(int,int)> rec=[&](int size,int j){
   if(size==4){auto W=C;std::sort(W.begin(),W.end());V.insert(W);return;}
   for(int i=j;i<n;++i)if(std::find(A.begin(),A.end(),H[i])==A.end()){C[size]=H[i];rec(size+1,i+1);}
  };
  rec(A.size(),0);
 }
 std::cout<<"two-mode binary circuit unions "<<U.size()<<" width4 candidates "<<V.size()<<"\n";
 for(auto&A:V){for(int i:A)std::cout<<i<<' ';std::cout<<"\n";}
}
