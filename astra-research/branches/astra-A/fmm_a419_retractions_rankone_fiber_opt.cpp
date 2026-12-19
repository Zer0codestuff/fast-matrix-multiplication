#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <unordered_map>
#include <vector>
using U=uint64_t;
struct B {
 std::array<U,64>A{};U mask=0;unsigned r=0;
 U red(U x)const {for(U m=x&mask;m;m=x&mask)x^=A[63-__builtin_clzll(m)];return x;}
 bool add(U x){x=red(x);if(!x)return false;unsigned i=63-__builtin_clzll(x);A[i]=x;mask|=U(1)<<i;r++;return true;}
 std::vector<U>elements()const{std::vector<U>R{0};for(U z:A)if(z){unsigned n=R.size();for(unsigned i=0;i<n;i++)R.push_back(R[i]^z);}return R;}
};
U F[64][64];
struct E{U base;unsigned l,r,tail,li,ri;};
int main(){for(unsigned i=0;i<64;i++)for(unsigned j=0;j<64;j++){U w=0;for(unsigned r=0;r<6;r++)if(i>>r&1)w|=U(j)<<(r*6);F[i][j]=w;}
 unsigned N;std::cin>>N;B core;for(unsigned i=0;i<9;i++){U x;std::cin>>x;core.add(x);}if(core.r!=9)return 2;
 std::unordered_map<U,std::vector<U>>Fib;for(unsigned i=1;i<64;i++)for(unsigned j=1;j<64;j++)Fib[core.red(F[i][j])].push_back(F[i][j]);
 for(unsigned k=0;k<N;k++){
  unsigned it, n;std::cin>>it>>n;std::vector<E>A(n);
  for(auto&e:A){U x;std::cin>>x;e.tail=(x>>48)&63;e.li=(x>>54)&1;e.ri=(x>>55)&1;e.base=0;e.l=e.r=0;for(unsigned j=0;j<6;j++){e.base|=((x>>(8*j))&63)<<(6*j);e.l|=((x>>(8*j+6))&1)<<j;e.r|=((x>>(8*j+7))&1)<<j;}}
  std::map<std::tuple<int,int,int>,std::array<unsigned,3>>Best;std::array<unsigned,6>hist{};
  for(unsigned u=0;u<64;u++){
   auto B0=A;for(auto&e:B0){e.base^=F[u][e.tail];if(e.li)e.l^=u;if(e.ri)e.r^=u;}
   for(unsigned v=0;v<64;v++)for(unsigned w=0;w<64;w++){
    B C;for(auto&e:B0)C.add(core.red(e.base^F[e.l][v]^F[e.r][w]));hist[C.r]++;
    if(C.r>3)continue;
    B O;int count=0;
    for(U q:C.elements()){auto it=Fib.find(q);if(it!=Fib.end()){count+=it->second.size();for(U x:it->second)O.add(x);}}
    auto t=std::tuple(C.r,O.r,count);if(!Best.count(t))Best[t]={u,v,w};
   }
  }
  std::cout<<"case "<<it;for(unsigned t:hist)std::cout<<" "<<t;std::cout<<"\n";
  for(auto const&h:Best){auto[d,s,count]=h.first;std::cout<<"opt "<<it<<" "<<d<<" "<<s<<" "<<count;for(unsigned t:h.second)std::cout<<" "<<t;std::cout<<"\n";}
 }
}
