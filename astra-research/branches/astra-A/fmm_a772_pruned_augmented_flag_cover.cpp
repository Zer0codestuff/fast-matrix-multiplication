#include <cstdio>
#include <vector>
#include <array>
#include <set>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <fstream>
#include <string>
#include <functional>
#include <cstdlib>
#include <cstdint>
using U=uint64_t;
struct B {
 std::array<U,64>v{};int n=0;
 int add(U x){while(x){int i=63-__builtin_clzll(x);if(!v[i]){v[i]=x;n++;return 1;}x^=v[i];}return 0;}
 U rem(U x)const{for(int j=63;j>=0;j--)if(x>>j&1)x^=v[j];return x;}
};
int main(int argc,char**argv){
 if(argc!=4)return 1;
 std::ifstream in(argv[1]);std::ofstream out(argv[2]);long budget=std::atol(argv[3]);int cases;in>>cases;
 for(int k=0;k<cases;k++){
  int m,h,n,l;in>>m>>h>>n>>l;
  if(m>64){printf("%d unsupported dimension %d\n",k,m);return 3;}
  std::vector<U>V(n),T(l);for(auto&u:V)in>>u;for(auto&u:T)in>>u;
  B BY;for(U y:T)BY.add(y);
  int r=BY.n,q=h-1-r;
  std::map<U,std::vector<int>>G;
  for(int i=0;i<n;i++)G[BY.rem(V[i])].push_back(i);
  if(q<0){printf("%d complete flat m %d existing %d target %d\n",k,m,h,r);continue;}
  std::set<std::vector<U>>Seen;long tests=0,prunes=0;
  bool end=false,hit=false;std::vector<int>choice;
  std::function<void(std::vector<U>,B)> rec;
  rec=[&](std::vector<U>S,B X){
   if(end||hit)return;
   std::sort(S.begin(),S.end());if(!Seen.insert(S).second)return;
   if(++tests>budget){end=true;return;}
   B Z;std::vector<int>sel;
   for(U x:S){
    auto f=G.find(x);if(f==G.end())continue;
    for(int j:f->second)if(Z.add(V[j]))sel.push_back(j);
   }
   if(Z.n>=r+X.n){
    if(std::all_of(T.begin(),T.end(),[&](U x){return Z.rem(x)==0;})){hit=true;choice=sel;return;}
   }
   if(X.n==q)return;
   std::unordered_map<U,int>count;
   for(auto &[x,V0]:G){U u=X.rem(x);if(u)count[u]+=V0.size();}
   std::vector<std::pair<int,U>>C;
   for(auto &[x,n0]:count)C.emplace_back(n0,x);
   std::sort(C.begin(),C.end(),[](auto u,auto v){return u>v;});
   int mass=Z.n,p0=0;bool can=false;
   for(int j=1;j<=q-X.n;j++){
    size_t u=j>=30?C.size():std::min(C.size(),size_t((1U<<j)-1));
    while(p0<int(u))mass+=C[p0++].first;
    if(mass>=r+X.n+j){can=true;break;}
   }
   if(!can){prunes++;return;}
   for(auto &[w,x]:C){
    B X0=X;if(!X0.add(x))return;
    std::vector<U>S0=S;for(U u:S)S0.push_back(u^x);
    rec(S0,X0);if(end||hit)return;
   }
  };
  rec({0},B{});
  printf("%d %s dimension %d existing %d target %d labels %zu q %d tests %ld prunes %ld\n",k,hit?"POSITIVE":(end?"incomplete":"complete"),m,h,r,G.size(),q,tests,prunes);fflush(stdout);
  out<<k<<" "<<(hit?1:(end?2:0))<<" "<<choice.size();for(int i:choice)out<<" "<<i;out<<"\n";
 }
}
