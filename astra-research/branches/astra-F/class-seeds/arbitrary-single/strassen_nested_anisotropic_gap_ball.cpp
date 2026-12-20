#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using U=unsigned long long;
using E=std::array<unsigned,2>;
int main(){U W;unsigned a,b,d,x,y,z;std::string name;
while(std::cin>>name>>W){
 std::array<std::vector<U>,3>I;
 for(auto &k:I){std::cin>>d;for(unsigned i=0;i<d;i++){U v;std::cin>>v; k.push_back(v);}}
 // The first input mask is repeated after the three lists, to protect parsing.
 U v0;std::cin>>v0;assert(W==v0);
 for(unsigned q=0;q<9;q++){
  std::cin>>a>>b>>x>>y;std::vector<E>S(x),T(y);
  for(auto &u:S)std::cin>>u[0]>>u[1];for(auto &u:T)std::cin>>u[0]>>u[1];
  auto upper=[&](unsigned j,unsigned k,bool extra){
   std::array<U,48>A{};U loop=0;
   auto build=[&](const std::vector<E>&E0){for(auto [l,r]:E0)if(l==r)loop|=U(1)<<l;else{A[l]|=U(1)<<r;A[r]|=U(1)<<l;}};
   build(S);if(extra)build(T);
   std::vector<std::pair<U,U>> L{{0,W}};
   for(unsigned q=0;q<48;q++)if(!((loop|W)>>q&1)){
    const unsigned n=L.size();for(unsigned p=0;p<n;p++)if(!(L[p].first&A[q]))L.emplace_back(L[p].first|(U(1)<<q),L[p].second&~A[q]);
   }
   int best=0;
   std::vector<U> B;for(U x:I[j])for(U y:I[k])B.push_back(x&y);std::sort(B.begin(),B.end());B.erase(std::unique(B.begin(),B.end()),B.end());
   for(auto [u,v]:L)for(U x:B)best=std::max(best,__builtin_popcountll(u|(v&x)));
   return best;
  };
  std::cout<<name<<' '<<a<<' '<<b<<' '<<x<<' '<<y<<' '<<upper(0,1,false)<<' '<<upper(1,2,false)<<' '<<upper(0,2,true)<<'\n';
 }
}
}
