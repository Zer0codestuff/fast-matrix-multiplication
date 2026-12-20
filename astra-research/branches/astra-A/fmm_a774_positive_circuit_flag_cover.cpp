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
std::vector<U> expand(std::vector<U> E,U v){
 if(std::binary_search(E.begin(),E.end(),v))return E;
 auto n=E.size();for(size_t i=0;i<n;i++)E.push_back(E[i]^v);
 std::sort(E.begin(),E.end());return E;
}
std::vector<U> mk(std::initializer_list<U>L){
 std::vector<U>E{0};for(U v:L)E=expand(E,v);return E;
}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 std::ifstream in(argv[1]);std::ofstream out(argv[2]);long budget=std::atol(argv[3]);int cases;in>>cases;
 for(int k=0;k<cases;k++){
  int m,h,n,l;in>>m>>h>>n>>l;
  if(m>64){printf("%d unsupported dimension %d\n",k,m);return 3;}
  std::vector<U>V(n),T(l);for(auto&u:V)in>>u;for(auto&u:T)in>>u;
  B BY;for(U y:T)BY.add(y);
  int r=BY.n,q=h-1-r;
  if(q<0){printf("%d complete flat m %d existing %d target %d\n",k,m,h,r);continue;}
  if(q>4){printf("quotient budget %d not supported\n",q);return 4;}
  std::map<U,std::vector<int>>G;
  for(int i=0;i<n;i++)G[BY.rem(V[i])].push_back(i);
  B Z0;for(int i:G[0])Z0.add(V[i]);
  if(Z0.n==r){printf("positive raw trivial?\n");return 5;}
  std::vector<U>X,Y;
  std::set<std::vector<U>>low,middle,high;
  for(auto &[x,Q]:G)if(x){
   X.push_back(x);Y.push_back(V[Q[0]]);
   if(q>=1&&std::any_of(Q.begin(),Q.end(),[&](int i){return Z0.rem(V[i]^V[Q[0]])!=0;}))low.insert(mk({x}));
  }
  std::unordered_map<U,int>ix;for(int i=0;i<int(X.size());i++)ix[X[i]]=i;
  std::unordered_map<U,std::vector<std::pair<int,int>>>pairs;
  for(int i=0;i<int(X.size());i++)for(int j=i+1;j<int(X.size());j++){
   U w=X[i]^X[j];if(q>=3)pairs[w].emplace_back(i,j);
   if(q<2)continue;
   auto f=ix.find(w);if(f!=ix.end()&&f->second>j&&Z0.rem(Y[i]^Y[j]^Y[f->second]))low.insert(mk({X[i],X[j]}));
  }
  if(q>=3)for(auto &[c,Q]:pairs)for(size_t i=0;i<Q.size();i++)for(size_t j=i+1;j<Q.size();j++){
   auto[a,b]=Q[i];auto[d,e]=Q[j]; // Equal grades, distinct pair indices imply four distinct nonzero labels.
   if(Z0.rem(Y[a]^Y[b]^Y[d]^Y[e]))middle.insert(mk({X[a],X[b],X[d]}));
  }
  if(q==4)for(int i=0;i<int(X.size());i++)for(int j=i+1;j<int(X.size());j++)for(int k=j+1;k<int(X.size());k++){
   auto h0=pairs.find(X[i]^X[j]^X[k]);if(h0==pairs.end())continue;
   for(auto &[a,b]:h0->second)if(a>k&&Z0.rem(Y[i]^Y[j]^Y[k]^Y[a]^Y[b]))high.insert(mk({X[i],X[j],X[k],X[a]}));
  }
  long tests=0;bool end=false,hit=false;std::vector<int>choice;std::set<std::vector<U>>Seen;
  auto test=[&](const std::vector<U>&S){
   if(end||hit)return;
   if(!Seen.insert(S).second)return;
   if(++tests>budget){end=true;return;}
   int p=__builtin_ctzll(S.size());
   int num=0;for(U x:S){auto f=G.find(x);if(f!=G.end())num+=f->second.size();}
   if(num<r+p)return;
   B Z;std::vector<int>sel;
   for(U x:S){auto f=G.find(x);if(f==G.end())continue;for(int j:f->second)if(Z.add(V[j]))sel.push_back(j);}
   if(Z.n>=r+p){
    if(std::all_of(T.begin(),T.end(),[&](U x){return Z.rem(x)==0;})){hit=true;choice=sel;}
   }
  };
  for(auto &S:high)test(S);
  for(auto &S:middle){test(S);if(q==4)for(U x:X)test(expand(S,x));}
  std::set<std::vector<U>>Visited;
  std::function<void(const std::vector<U>&)>rec;
  rec=[&](const std::vector<U>&S){
   if(end||hit||!Visited.insert(S).second)return;
   test(S);if(S.size()>=(1U<<q))return;
   for(auto &p:low){
    auto T=S;
    for(U v:p){
     T=expand(T,v);
     if(T.size()>(1U<<q))break;
    }
    if(T.size()<= (1U<<q)&&T.size()>S.size())rec(T);
    if(end||hit)return;
   }
  };
  rec({0});
  printf("%d %s dim %d existing %d target %d zero %d q %d positive-min-spans %zu/%zu/%zu flags %ld\n",k,hit?"POSITIVE":(end?"incomplete":"complete"),m,h,r,Z0.n,q,low.size(),middle.size(),high.size(),tests);fflush(stdout);
  out<<k<<" "<<(hit?1:(end?2:0))<<" "<<choice.size();for(int i:choice)out<<" "<<i;out<<"\n";
 }
}
