#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <set>
#include <algorithm>
using U=uint32_t;
struct E{
 std::array<U,20>B{},P{};
 bool add(U x,U p=0){for(U k=0;k<20;k++)if(x>>k&1){if(B[k]){x^=B[k];p^=P[k];}else{B[k]=x;P[k]=p;return true;}}return false;}
 std::pair<U,U> norm(U x){U p=0;for(U k=0;k<20;k++)if((x>>k&1)&&B[k]){x^=B[k];p^=P[k];}return {x,p};}
};
struct Atom { U x,u,v; };
int main(){
 const std::array<U,3>a={1,2,4},b={2,8,16};std::array<U,6>S{};
 for(U j=0;j<3;j++)for(U k=0;k<2;k++)S[2*j+k]=(a[j]<<(5*k))^(b[j]<<(5*(2+k)));
 E B;for(U x:S)assert(B.add(x));
 std::map<U,std::vector<Atom>> H;
 for(U u=1;u<16;u++)for(U v=1;v<32;v++){
  U x=0;for(U k=0;k<4;k++)if(u>>k&1)x|=v<<(5*k);
  H[B.norm(x).first].push_back({x,u,v});
 }
 std::vector<U>G;std::vector<std::vector<Atom>>A(1u<<20);
 for(auto &q:H){A[q.first]=q.second;if(q.first)G.push_back(q.first);}
 unsigned bad=0,tested=0;
 for(unsigned i=0;i<G.size();i++)for(unsigned j=i+1;j<G.size();j++)for(unsigned k=j+1;k<G.size();k++){
  U p=G[i],q=G[j],r=G[k];if((p^q)==r)continue;
  std::array<U,8>Z={0,p,q,r,p^q,p^r,q^r,p^q^r};
  unsigned n=0;for(U z:Z)n+=A[z].size();if(n<9)continue;
  // Canonical first three independent realized grades, to avoid duplicate span checks.
  U zzp=0,zzq=0,zzr=0;std::sort(Z.begin(),Z.end());
  for(U z:Z)if(z&&!A[z].empty()){
   if(!zzp)zzp=z;else if(!zzq)zzq=z;else if(z!=(zzp^zzq)){zzr=z;break;}
  }
  if(p!=zzp||q!=zzq||r!=zzr)continue;
  E C;std::vector<Atom>S0;
  for(U z:Z)for(auto x:A[z])if(C.add(x.x,1u<<S0.size()))S0.push_back(x);
  ++tested;if(S0.size()!=9)continue;
  std::array<U,9>W{};for(U j0=0;j0<6;j0++){
   auto [left,m]=C.norm(S[j0]);assert(!left);for(U t=0;t<9;t++)if(m>>t&1)W[t]|=1u<<j0;
  }
  for(U i0=0;i0<9;i0++){assert(W[i0]);std::cout<<"ATOM "<<S0[i0].u<<" "<<S0[i0].v<<" "<<W[i0]<<"\n";}
  std::cout<<"SAT "<<G.size()<<" "<<tested<<"\n";return 0;
 }
 std::cout<<"UNSAT "<<G.size()<<" "<<tested<<"\n";
}
