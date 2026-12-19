#include <bit>

#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint64_t;
bool add(std::array<U,64>& b,U x){while(x){int i=std::countr_zero(x);if(!b[i]){b[i]=x;return true;}x^=b[i];}return false;}
int main(){unsigned n,d,r,q,ts; U nc;int v;std::cin>>n>>d>>r>>q>>ts>>nc>>v;assert(n==154&&d==30&&r==11&&q==4);std::unordered_map<U,std::vector<U>> G;for(unsigned i=0;i<n;i++){U p,x;std::cin>>p>>x;G[p].push_back(x);}
 std::vector<U>L;for(auto&p:G)if(p.first)L.push_back(p.first);std::sort(L.begin(),L.end());U trials=0,ind=0,ranked=0,best=0;std::array<U,16>S;
 for(unsigned i=0;i<L.size();i++)for(unsigned j=i+1;j<L.size();j++)for(unsigned k=j+1;k<L.size();k++)for(unsigned l=k+1;l<L.size();l++){
  ++trials;std::array<U,4>B{L[i],L[j],L[k],L[l]};S[0]=0;unsigned size=1;
  for(U x:B){for(unsigned b=0;b<size;b++)S[size+b]=S[b]^x;size*=2;}
  if(std::count(S.begin(),S.end(),U(0))!=1)continue;++ind;
  unsigned u=0;std::array<const std::vector<U>*,16>H{};size=0;
  for(U x:S){auto y=G.find(x);if(y!=G.end()){H[size++]=&y->second;u+=y->second.size();}}
  if(u<r+q)continue;++ranked;
  std::array<U,64>R{};unsigned rr=0;
  for(unsigned i0=0;i0<size;i0++)for(U x:*H[i0])rr+=add(R,x);
  best=std::max<U>(best,rr);if(rr>=r+q){std::cout<<"WIN ";for(U x:B)std::cout<<x<<' ';std::cout<<'\n';return 0;}
 }
 std::cout<<"DONE labels "<<L.size()<<" trials "<<trials<<" independent "<<ind<<" rank_tested "<<ranked<<" max_among_tested "<<best<<'\n';
}
