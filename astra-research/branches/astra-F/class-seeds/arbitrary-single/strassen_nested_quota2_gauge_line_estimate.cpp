#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint64_t;using Q=std::array<U,3>;
struct Hash {size_t operator()(Q x)const{U a=x[0]^(x[1]*0xa0761d6478bd642fULL)^(x[2]*0xe7037ed1a0b428dbULL);a^=a>>29;return (a*0x2127599bf4325c37ULL)^(a>>47);}};
int main(int argc,char**argv){if(argc<2)return 2;std::ifstream input(argv[1]);
 std::unordered_map<Q,unsigned,Hash>M;std::vector<std::pair<Q,U>>L;unsigned a,b,c,d;Q q;
 while(input>>a>>b>>c>>d>>q[0]>>q[1]>>q[2])if(q!=Q{}){auto [i,yes]=M.try_emplace(q,L.size());if(yes)L.push_back({q,0});++L[i->second].second;}
 U lines=0,pairs=0,two=0;unsigned max=0;
 for(unsigned i=0;i<L.size();i++){
  const U p=L[i].second;two+=p*(p-1)/2;
  for(unsigned j=i+1;j<L.size();j++){
   Q q={L[i].first[0]^L[j].first[0],L[i].first[1]^L[j].first[1],L[i].first[2]^L[j].first[2]};auto k=M.find(q);
   if(k==M.end()||k->second<=j)continue;
   ++lines;pairs+=p*L[j].second*L[k->second].second;
  }
  if(p>max)max=p;
 }
 std::cout<<"nonzero buckets "<<L.size()<<" max "<<max<<" lines "<<lines<<" pair triples "<<pairs<<" two-other classes before zero pair "<<two<<'\n';
}
