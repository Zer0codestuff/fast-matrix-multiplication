#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <map>
#include <set>
#include <chrono>
using U=uint32_t;using Z=uint64_t;
struct E{
 std::array<Z,36>B{};std::array<U,36>C{};
 bool add(Z x,U f=0){for(U k=0;k<36;k++)if(x>>k&1){if(B[k]){x^=B[k];f^=C[k];}else{B[k]=x;C[k]=f;return true;}}return false;}
 std::pair<Z,U> rem(Z x)const{U c=0;for(U k=0;k<36;k++)if((x>>k&1)&&B[k]){x^=B[k];c^=C[k];}return {x,c};}
};
Z dy(U u,U w){Z x=0;for(U j=0;j<6;j++)if(w>>j&1)x|=Z(u)<<(6*j);return x;}
struct Atom{U u,w;Z z;};
int main(int argc,char**argv){
 U S;std::cin>>S;auto start=std::chrono::steady_clock::now();unsigned secs=argc>1?atoi(argv[1]):60;
 for(U sample=0;sample<S;sample++){
  U x,n;std::cin>>x>>n;std::vector<std::array<U,3>>T(n);for(auto&t:T)for(auto&f:t)std::cin>>f;
  E P,F;U d=0;std::array<Z,8>C{};for(auto t:T){
   Z p=dy(t[0],t[2]);d+=P.add(p);
   for(U q=t[1];q;q&=q-1)C[__builtin_ctz(q)]^=p;
  }
  for(Z c:C)assert(F.add(c));
  std::map<Z,std::vector<Atom>> H;
  for(U u=1;u<64;u++)for(U w=1;w<64;w++){
   Z z=dy(u,w);if(P.rem(z).first)continue;H[F.rem(z).first].push_back({u,w,z});
  }
  std::vector<Z>G;U atoms=0;for(auto &[g,v]:H){atoms+=v.size();if(g)G.push_back(g);}
  unsigned maxrank=0,tested=0;bool found=false;uint64_t trials=0;
  std::array<Z,5>I{};std::set<std::array<Z,5>>seen;
  auto visit=[&](){
   E B;for(Z z:I)if(!B.add(z))return;
   std::array<Z,32>J{};for(U q=1;q<32;q++)J[q]=J[q&(q-1)]^I[__builtin_ctz(q)];
   std::vector<Atom>V;unsigned num=0;
   for(Z z:J){auto it=H.find(z);if(it!=H.end())num+=it->second.size();}
   if(num<13)return;
   std::sort(J.begin(),J.end());std::array<Z,5>K0={J[1],J[2],J[4],J[8],J[16]};if(!seen.insert(K0).second)return;
   E W;std::vector<Atom>Q;U r=0;
   for(Z z:J){auto it=H.find(z);if(it!=H.end())for(auto a:it->second)if(W.add(a.z,1u<<r)){Q.push_back(a);++r;}}
   assert(r<=13);maxrank=std::max(maxrank,r);++tested;
   std::array<U,13>Y{};
   for(U j=0;j<8;j++){
    auto [x,z]=W.rem(C[j]);if(x)return;for(U q=z;q;q&=q-1)Y[__builtin_ctz(q)]|=1u<<j;
   }
   std::cout<<"WIN "<<sample<<" "<<x<<" "<<r<<"\n";
   for(U i=0;i<r;i++){assert(Y[i]);std::cout<<"ATOM "<<Q[i].u<<" "<<Y[i]<<" "<<Q[i].w<<"\n";}
   found=true;
  };
  auto walk=[&](auto &&self,U off,U k)->void{
   if(found||trials>=2000000)return;
   if(k==5){++trials;visit();return;}
   for(U p=off;p+5-k<=G.size();p++){I[k]=G[p];self(self,p+1,k+1);if(found||trials>=2000000)return;}
  };
  walk(walk,0,0);
  std::cout<<"CHECK "<<sample<<" "<<x<<" "<<n<<" "<<d<<" "<<atoms<<" "<<G.size()<<" "<<trials<<" "<<tested<<" "<<maxrank<<" "<<(trials>=2000000)<<"\n"<<std::flush;
  if(found||std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>secs)break;
 }
}
