// Exact abstract within-class rank-two coset packing in the seven-dimensional
// selected-slot corrective trace, preserving independence across classes.
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=unsigned;using W=uint64_t;
struct Lin{std::array<U,7>A{};unsigned r=0;
 bool add(U x){while(x){const unsigned t=31-__builtin_clz(x);if(!A[t]){A[t]=x;++r;return true;}x^=A[t];}return false;}
 W canon(){for(unsigned i=0;i<7;i++)if(A[i])for(unsigned j=i+1;j<7;j++)if(A[j]>>i&1)A[j]^=A[i];W n=0;for(unsigned i=0;i<7;i++)n|=W(A[i])<<(7*i);return n;}
};
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 unsigned n;std::cin>>n;std::map<unsigned,std::vector<std::vector<U>>> S;
 for(unsigned k=0;k<n;k++){
  unsigned j,r;std::cin>>j>>r;auto &C=S[j];assert(j==k);
  for(unsigned e=0;e<r;e++){unsigned t;std::cin>>t;assert(t>=2&&t<=5);std::vector<U> V(t);for(auto &u:V){std::cin>>u;assert(u<4);}assert(!V[0]);C.push_back(V);}
 }
 unsigned j,ell,nz;W count=0,passed=0,classes=0,joins=0;
 while(std::cin>>j>>ell>>nz){
  std::array<bool,128> P{};std::array<std::vector<U>,4>R;
  for(unsigned i=0;i<nz;i++){U u;std::cin>>u;assert(u&&u<128&&!P[u]);P[u]=true;R[u>>5].push_back(u);}
  assert(R[0].empty()||(R[0].size()==1&&R[0][0]==ell));
  std::map<std::vector<U>,std::set<W>> cache;
  auto get=[&](const std::vector<U>&S)->const std::set<W>&{
   auto it=cache.find(S);if(it!=cache.end())return it->second;
   std::set<W> A;std::vector<U> T;
   auto rec=[&](auto &self,unsigned d,Lin B)->void{
    ++classes;if(d==S.size()){A.insert(B.canon());return;}
    for(U u:R[S[d]]){
     bool ok=true;for(U v:T)if(!P[u^v]){ok=false;break;}
     if(!ok)continue;
     Lin C=B;if(!C.add(u))continue;
     T.push_back(u);self(self,d+1,C);T.pop_back();
    }
   };rec(rec,1,Lin{});
   return cache.emplace(S,std::move(A)).first->second;
  };
  std::cout<<j;
  for(auto &[k,C]:S){
   ++count;bool valid=true;std::vector<const std::set<W>*> A;
   for(auto &t:C){const auto &U=get(t);if(U.empty()){valid=false;break;}A.push_back(&U);}
   if(!valid)continue;
   std::sort(A.begin(),A.end(),[](auto a,auto b){return a->size()<b->size();});
   auto rec=[&](auto &self,unsigned d,Lin B)->bool{
    ++joins;if(d==A.size())return true;
    for(W z:*A[d]){
     Lin C=B;bool ok=true;
     for(;z;z>>=7){U v=z&127;if(v&&!C.add(v)){ok=false;break;}}
     if(ok&&self(self,d+1,C))return true;
    }
    return false;
   };
   if(rec(rec,0,Lin{})){++passed;std::cout<<' '<<k;}
  }
  std::cout<<'\n';
 }
 std::cerr<<"profile tests "<<count<<" positive "<<passed<<" class enumeration nodes "<<classes<<" direct-sum nodes "<<joins<<'\n';
}
