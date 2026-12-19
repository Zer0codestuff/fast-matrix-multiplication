// Same exact color-refined relation-code canonical form as deep_removals_types.one.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using U=unsigned;
using Codes=std::array<std::vector<U>,3>;
struct Canon{
 U n;const Codes &X;
 std::vector<std::vector<U>> colors;
 std::array<U,16>P{};
 Codes best{};bool first=true;std::uint64_t tests=0;
 void graph(){
   std::vector<std::vector<U>> G(n+3);auto edge=[&](U i,U j){G[i].push_back(j);G[j].push_back(i);};
   for(U m=0;m<3;m++)for(U s:X[m])if(s){U j=G.size();G.emplace_back();edge(n+m,j);while(s){U k=__builtin_ctz(s);s&=s-1;edge(k,j);}}
   std::vector<U> c(G.size(),2),q(G.size());U classes=3;
   for(U i=0;i<n;i++)c[i]=0;for(U i=n;i<n+3;i++)c[i]=1;
   for(;;){
    std::vector<std::pair<U,std::vector<U>>> K;K.reserve(G.size());
    for(U i=0;i<G.size();i++){
     std::vector<U> d;for(U j:G[i])d.push_back(c[j]);std::sort(d.begin(),d.end());K.emplace_back(c[i],d);
    }
    auto Z=K;std::sort(Z.begin(),Z.end());Z.erase(std::unique(Z.begin(),Z.end()),Z.end());
    for(U i=0;i<K.size();i++)q[i]=std::lower_bound(Z.begin(),Z.end(),K[i])-Z.begin();
    if(Z.size()==classes)break;classes=Z.size();c=q;
   }
   std::vector<std::vector<U>> A(classes);for(U i=0;i<n;i++)A[q[i]].push_back(i);
   for(auto &v:A)if(!v.empty())colors.push_back(v);
 }
 void leaf(){
  ++tests;Codes C;
  for(U m=0;m<3;m++){
   auto&B=C[m];B.reserve(X[m].size());
   for(U s:X[m]){U q=0;while(s){U k=__builtin_ctz(s);s&=s-1;q|=P[k];}B.push_back(q);}
   std::sort(B.begin(),B.end());
  }
  std::sort(C.begin(),C.end());if(first||C<best){best=std::move(C);first=false;}
 }
 void visit(U j,U k){
  if(j==colors.size()){leaf();return;}
  auto&a=colors[j];do{
    for(U i=0;i<a.size();i++)P[a[i]]=1u<<(k+i);
    visit(j+1,k+a.size());
  }while(std::next_permutation(a.begin(),a.end()));
 }
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 U n;if(!(std::cin>>n)||n<1||n>16)return 1;
 std::uint64_t tag;
 while(std::cin>>tag){
  Codes X;
  for(auto&v:X){U m;if(!(std::cin>>m))return 2;for(U i=0;i<m;i++){U x;std::cin>>x;v.push_back(x);}}
  Canon C{n,X};C.graph();C.visit(0,0);
  std::cout<<tag<<' '<<C.tests;for(auto&v:C.best){std::cout<<' '<<v.size();for(U x:v)std::cout<<' '<<x;}std::cout<<'\n';
 }
}
