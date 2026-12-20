// Full shared occupied gauges for the rank-two pattern projection, with unoccupied gauges relaxed.
struct GaugeRow{std::array<unsigned,7>g{};std::array<W,32> raw{};};
void gauged(const std::array<unsigned,7>&F,const std::array<unsigned,7>&Off,const std::vector<Leaf>&Atlas,const std::array<const std::vector<std::array<unsigned char,36>>*,7>&P,const std::array<std::vector<unsigned>,7>&Options,unsigned orbit){
 std::vector<GaugeRow> rows;
 std::array<unsigned,7>x;
 auto rec=[&](auto &self,unsigned e)->void{
  if(e==7){GaugeRow R;R.g=x;rows.push_back(R);return;}
  for(auto a:Options[e]){x[e]=a;self(self,e+1);}
 };rec(rec,0);
 std::set<Leaf> remain;
 for(auto A:Atlas){
  bool ok=true;
  for(unsigned e=0;e<7;e++)if(!F[e]){
   if(std::none_of((*P[e])[A[e]].begin(),(*P[e])[A[e]].end(),[](unsigned char v){return v!=255;})){ok=false;break;}
   A[e]=0;
  }
  if(ok)remain.insert(A);
 }
 std::array<std::vector<std::vector<std::pair<unsigned,U>>>,7>N;
 unsigned stride=1;
 for(int e=6;e>=0;e--)if(F[e]){
  N[e].resize(P[e]->size());
  for(unsigned k=0;k<Options[e].size();k++){
   const auto g=Options[e][k];
   for(unsigned j=0;j<N[e].size();j++){
    const auto p=(*P[e])[j][g];if(p!=255)N[e][j].emplace_back(stride*k,unsigned(p)<<Off[e]);
   }
  }
  stride*=Options[e].size();
 }
 assert(stride==rows.size());
 std::vector<unsigned>E;
 for(unsigned e=0;e<7;e++)if(F[e])E.push_back(e);
 W ops=0;
 for(const auto&A:remain){
  bool ok=true;for(unsigned e:E)if(N[e][A[e]].empty()){ok=false;break;}
  if(!ok)continue;
  auto go=[&](auto &self,unsigned d,unsigned i,unsigned p)->void{
   if(d==E.size()){assert(p<2048);rows[i].raw[p>>6]|=W(1)<<(p&63);++ops;return;}
   const unsigned e=E[d];for(auto [k,v]:N[e][A[e]])self(self,d+1,i+k,p|v);
  };go(go,0,0,0);
 }
 for(auto &r:rows){
  std::cout<<"gauge";for(auto a:r.g)std::cout<<' '<<a;
  for(unsigned j=0;j<32;j++)for(W w=r.raw[j];w;w&=w-1)std::cout<<' '<<(64*j+__builtin_ctzll(w));
  std::cout<<'\n';
 }
 std::cerr<<"profile";for(auto a:F)std::cerr<<' '<<a;std::cerr<<" weight "<<orbit<<" gauge tuples "<<rows.size()<<" projected matrices surviving unoccupied relaxation "<<remain.size()<<" exact updates "<<ops<<'\n';
}
