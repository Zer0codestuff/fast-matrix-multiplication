#include "binary425_D455_one_double_triangle_exact.cpp"
#include <fstream>
using TS=array<Physical,3>;
using Key=array<array<U,20>,3>;
Key canon(const TS&T){Key K{};for(int c=0;c<3;c++)for(int k=0;k<20;k++)if(T[c].E[k]){U z=T[c].E[k];for(int j=k-1;j>=0;j--)if(z>>j&1)z^=K[c][j];K[c][k]=z;}return K;}
bool coarse(const TS&S){
 array<vector<LPair>,3>B;
 for(int h=0;h<3;h++){
  Physical K;for(auto t:universe){U z=0;if(S[h].coord(t.x,z)){B[h].push_back(t);K.insert(t.x);}}
  if(K.B.size()!=S[h].B.size())return false;
 }
 int d=0;
 for(int h=0;h<3;h++){
  auto [i,j]=others(h);bool A=false,C=false;
  for(auto u:B[i])for(auto v:B[j]){A|=u.a==v.a&&u.b!=v.b;C|=u.b==v.b&&u.a!=v.a;}
  if(!A&&!C)return false;d+=A&&C;
 }
 return d>=1;
}
struct Probe{
 Solve455 G;
 uint64_t pads=0,full=0,relax=0;
 map<int,uint64_t>counts;
 set<Key>seen;
 bool run(const TS&S,Alg&O){
  if(!seen.insert(canon(S)).second)return false;++counts[S[2].B.size()];
  if(S[2].B.size()==6){++full;if(!coarse(S))return false;++relax;return G.probe(S,O);}
  Physical P;for(int c=0;c<3;c++)for(U u:S[c].B)P.insert(u);assert(P.B.size()==7+S[2].B.size());
  set<U>seen0;
  for(auto t:universe){U z=S[2].rem(t.x);if(!z||!P.rem(t.x)||!seen0.insert(z).second)continue;
   TS T=S;assert(T[2].insert(t.x));++pads;if(run(T,O))return true;
  }
  return false;
 }
};
int main(int argc,char**argv){
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 ifstream in(argv[1]);string l;int charts=0;Probe P;
 while(getline(in,l))if(l.starts_with("PASS ")){
  vector<string>T;istringstream I(l);string q;while(I>>q)T.push_back(q);
  TS L;for(int j=0;j<3;j++)assert(L[0].insert(pm(1u<<j,1u<<j)));
  int k=2,part=-1;unsigned a=0,b=0;vector<ABslot>H;
  while(k<int(T.size())){
   if(T[k]=="FIRST"||T[k]=="SECOND"||T[k]=="THIRD"){part++;a=1u<<part;b=a;++k;continue;}
   if(T[k]=="COSET"){assert(L[1].insert(stoul(T[k+1])));k+=2;continue;}
   if(T[k]=="CLEANRANK"){assert(L[2].B.size()==size_t(stoul(T[k+1])));break;}
   U u=stoul(T[k]),v=stoul(T[k+1]);assert(a&&b&&u&&v);
   auto h=slot(LA(a,1)^LA(u,2),LB(v,1)^LB(b,2));if(!part)assert(L[1].insert(h.x[1]));L[2].insert(h.x[2]);H.push_back(h);k+=2;
  }
  assert(H.size()==7);for(auto h:H)assert(!L[1].rem(h.x[1]));
  ++charts;Alg O;if(P.run(L,O)){cout<<"EXACT_SUCCESS_TERMS "<<O.size()<<endl;for(auto u:O)cout<<u[0]<<' '<<u[1]<<' '<<u[2]<<'\n';return 0;}
  if(charts%400==0)cout<<"progress "<<charts<<" full "<<P.full<<" relax "<<P.relax<<" pads "<<P.pads<<" signs "<<P.G.signs<<" pairpass "<<P.G.pass<<" basis7 "<<P.G.pre<<" exact "<<P.G.full<<endl;
 }
 cout<<"SUMMARY "<<charts<<" full "<<P.full<<" relax "<<P.relax<<" pads "<<P.pads<<" signs "<<P.G.signs<<" pairpass "<<P.G.pass<<" basis7 "<<P.G.pre<<" exact "<<P.G.full<<endl;
 for(auto [k,v]:P.counts)cout<<k<<' '<<v<<endl;
 for(auto [k,v]:P.G.hist)cout<<"high "<<k<<' '<<v<<endl;
}
