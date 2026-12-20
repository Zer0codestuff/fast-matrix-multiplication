#include <array>
#include <iostream>
#include <vector>
#include <cassert>
#include <map>
using U=unsigned;using W=unsigned long long;
struct R{std::array<U,4> endpoint,raw;std::array<W,7> gauge;U center;};
int main(){U i,w,n;W cases=0,all=0;
std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
while(std::cin>>i>>w>>n){
 std::map<U,std::vector<R>> M;W pairs=0;bool hit=false;
 for(U j=0;j<n;j++){
  R r;for(U &u:r.endpoint)std::cin>>u;
  std::cin>>r.center>>r.raw[0]>>r.raw[1]>>r.raw[2];r.raw[3]=0;
  for(W &u:r.gauge){std::cin>>u;assert(u);}
  for(U a:r.endpoint)assert(a!=r.center);
  M[r.center].push_back(r);
 }
 for(auto &[p,V]:M){
  for(U a=0;a<V.size()&&!hit;a++)for(U b=0;b<a&&!hit;b++){
   ++pairs;const auto &A=V[a],&B=V[b];bool ok=true;
   for(U q:A.endpoint)for(U s:B.endpoint)if(q==s)ok=false;
   if(!ok)continue;
   for(U j=0;j<7;j++)if(!(A.gauge[j]&B.gauge[j])){ok=false;break;}
   if(!ok)continue;
   std::array<U,10>Z{};U r=0;
   for(auto *L:{&A,&B})for(U j=0;j<3;j++){
    U x=L->raw[j];assert(x<1024);
    while(x){U t=31-__builtin_clz(x);if(!Z[t]){Z[t]=x;++r;break;}x^=Z[t];}
   }
   if(r==6)hit=true;
  }
  if(hit)break;
 }
 std::cout<<i<<' '<<w<<' '<<n<<' '<<M.size()<<' '<<pairs<<' '<<hit<<'\n';++cases;all+=pairs;
}
std::cerr<<"geometries "<<cases<<" candidate pairs "<<all<<'\n';
}
