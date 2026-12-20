#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using U=unsigned long long;
int main(){U W,F;std::string name;unsigned n;
while(std::cin>>name>>W>>F>>n){
 assert(__builtin_popcountll(W)==32 && !(F&~W));
 std::vector<std::pair<U,unsigned>> C;
 U active=0;
 for(unsigned j=0;j<n;j++){U a;unsigned b;std::cin>>a>>b;assert(!(a&(F|~W)) && b<(unsigned)__builtin_popcountll(a));C.push_back({a,b});active|=a;}
 U free=W&~(F|active);std::vector<U> v;
 for(U t=active;t;t&=t-1)v.push_back(t&-t);
 std::vector<U> best;U nodes=0;
 auto rec=[&](auto &self,unsigned st,unsigned k,U s)->bool{
  ++nodes;
  for(auto [m,b]:C)if((unsigned)__builtin_popcountll(s&m)>b)return false;
  if(!k){best={s|free};return true;}
  for(unsigned j=st;j+k<=v.size();j++)if(self(self,j+1,k-1,s|v[j]))return true;
  return false;
 };
 unsigned k=0;
 for(;k<=v.size();k++)if(!rec(rec,0,k,0))break;
 assert(!best.empty());
 std::cout<<name<<' '<<F<<' '<<active<<' '<<free<<' '<<n<<' '<<nodes<<' '<<32-(k-1)-__builtin_popcountll(free)<<' '<<best[0]<<std::endl;
}
}
