// Full shared occupied gauges for the rank-two pattern projection, with unoccupied gauges relaxed.
struct GaugeRow{std::array<unsigned,7>g{};std::array<W,32> raw{};};
void gauged(const std::array<unsigned,7>&F,const std::array<unsigned,7>&Off,const std::vector<Leaf>&Atlas,const std::array<const std::vector<std::array<unsigned char,36>>*,7>&P,const std::array<std::vector<unsigned>,7>&Options,unsigned orbit){
 std::vector<GaugeRow> rows;
 std::array<unsigned,7>x;
 auto rec=[&](auto &self,unsigned e)->void{
  if(e==7){GaugeRow R;R.g=x;rows.push_back(R);return;}
  for(auto a:Options[e]){x[e]=a;self(self,e+1);}
 };rec(rec,0);
 std::vector<Leaf> remain;remain.reserve(Atlas.size());
 for(const auto&A:Atlas){
  bool ok=true;
  for(unsigned e=0;e<7;e++)if(!F[e]&&std::none_of((*P[e])[A[e]].begin(),(*P[e])[A[e]].end(),[](unsigned char v){return v!=255;})){ok=false;break;}
  if(ok)remain.push_back(A);
 }
 std::array<std::vector<std::vector<U>>,7>N;
 for(unsigned e=0;e<7;e++)if(F[e]){
  N[e].resize(36);
  for(unsigned g:Options[e]){
   auto &x=N[e][g];x.resize(P[e]->size());
   for(unsigned j=0;j<x.size();j++){
    const auto p=(*P[e])[j][g];x[j]=p==255?2048:unsigned(p)<<Off[e];
   }
  }
 }
 for(auto &r:rows){
  for(const auto&A:remain){
   unsigned p=0;
   for(unsigned e=0;e<7;e++)if(F[e])p|=N[e][r.g[e]][A[e]];
   if(p<2048)r.raw[p>>6]|=W(1)<<(p&63);
  }
  std::cout<<"gauge";for(auto a:r.g)std::cout<<' '<<a;
  for(unsigned j=0;j<32;j++)for(W w=r.raw[j];w;w&=w-1)std::cout<<' '<<(64*j+__builtin_ctzll(w));
  std::cout<<'\n';
 }
 std::cerr<<"profile";for(auto a:F)std::cerr<<' '<<a;std::cerr<<" weight "<<orbit<<" gauge tuples "<<rows.size()<<" matrices surviving unoccupied relaxation "<<remain.size()<<'\n';
}
