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
 const std::array<U,3>a={0,1,2},b={4,8,16};std::array<U,6>S{};
 for(U j=0;j<3;j++)for(U k=0;k<2;k++)S[2*j+k]=(a[j]<<(5*k))^(b[j]<<(5*(2+k)));
 E B;for(U x:S)assert(B.add(x));
 std::map<U,std::vector<Atom>> H;
 for(U u=1;u<16;u++)for(U v=1;v<32;v++){
  U x=0;for(U k=0;k<4;k++)if(u>>k&1)x|=v<<(5*k);
  H[B.norm(x).first].push_back({x,u,v});
 }
 std::vector<U>G;std::vector<std::vector<Atom>>A(1u<<20);
 for(auto &q:H){A[q.first]=q.second;if(q.first)G.push_back(q.first);}
 unsigned tested=0,spaces=0,bases=0;std::map<unsigned,unsigned> hist;
 std::set<std::array<uint64_t,10>> save;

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
  E C;std::vector<Atom>S0;unsigned spin=0;
  for(U z:Z)for(auto x:A[z]){S0.push_back(x);spin+=C.add(x.x);}
  ++tested;if(spin!=9)continue;
  spaces++;hist[S0.size()]++;assert(S0.size()<30);
  for(unsigned m=511;m<(1u<<S0.size());){
   E F;unsigned v=0;std::array<unsigned,9>I{};unsigned n0=0;
   for(unsigned u=0;u<S0.size();u++)if(m>>u&1){I[n0]=u;v+=F.add(S0[u].x,1u<<n0);++n0;}
   assert(n0==9);
   if(v==9){
    std::array<U,9>W{};
    for(U j0=0;j0<6;j0++){
     auto [q,b]=F.norm(S[j0]);assert(!q);
     for(U t=0;t<9;t++)if(b>>t&1)W[t]|=1u<<j0;
    }
    std::array<uint64_t,24>P{};
    for(U u=0;u<9;u++){
     assert(W[u]);
     uint64_t x=0;for(U r=0;r<6;r++)if(W[u]>>r&1)x|=uint64_t(S0[I[u]].u)<<(4*r);
     for(U p=0;p<24;p++)if(x>>p&1){if(P[p])x^=P[p];else{P[p]=x;break;}}
    }
    for(U p=0;p<24;p++)if(P[p])for(U q=0;q<p;q++)if(P[q]>>p&1)P[q]^=P[p];
    std::array<uint64_t,10>code{};unsigned k=0;
    for(U p=0;p<24;p++)if(P[p])code[k++]=P[p];assert(k==9);
    if(save.insert(code).second){
     std::cout<<"DYADS";
     for(unsigned u=0;u<9;u++)std::cout<<" "<<S0[I[u]].u<<" "<<S0[I[u]].v<<" "<<W[u];
     std::cout<<"\n";
    }
    ++bases;
   }
   unsigned low=m&-m,r=m+low;m=(((r^m)>>2)/low)|r;
  }
 }
 std::cout<<"DONE "<<G.size()<<" "<<tested<<" "<<spaces<<" "<<bases<<" "<<save.size()<<"\n";
 for(auto [k,v]:hist)std::cout<<"HIST "<<k<<" "<<v<<"\n";
}
