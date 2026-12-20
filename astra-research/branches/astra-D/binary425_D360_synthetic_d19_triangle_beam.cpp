#define D359_LIBRARY
#include "binary425_D359_d19_triangle_from_rank33_palettes.cpp"
#include <random>
struct H360 {Rect r;array<int,3> tags;};
vector<H360> allH;
struct St360{
 array<Physical,3>K;
 Physical F,E;
 array<U,3>S{};
 vector<int>high;
};
uint64_t nodes=0,eligible=0,full=0,beams=0;
array<uint64_t,8>hist{};
int tag(U a,U b){return int(a-1)*31+int(b-1);}
vector<int> basis_sig(const St360&S){
 vector<int>R;
 for(int h=0;h<3;h++){
  R.push_back(int(S.K[h].B.size()));
  array<U,20>E=S.K[h].E;array<U,20>C=S.K[h].C;
  for(int i=0;i<20;i++)if(E[i]){
   for(int j=i-1;j>=0;j--)if(E[i]>>j&1)E[i]^=E[j],C[i]^=C[j];
   R.push_back(int(E[i]));R.push_back(int(__builtin_parity(C[i]&S.S[h])));
  }
 }
 array<U,20>E=S.E.E;
 for(int i=0;i<20;i++)if(E[i]){
  for(int j=i-1;j>=0;j--)if(E[i]>>j&1)E[i]^=E[j];
  R.push_back(int(E[i]));
 }
 return R;
}
array<vector<int8_t>,3>lookup(const St360&S){
 array<vector<int8_t>,3>M;
 for(int c=0;c<3;c++){
  M[c].resize(465,-1);
  for(int i=0;i<465;i++){U w=0;if(S.K[c].coord(universe[i].x,w))M[c][i]=__builtin_parity(w&S.S[c]);}
 }
 return M;
}
bool synth(const St360&S0,const array<Lift,3>&L,Alg&O){
 if(S0.high.size()!=7)return false;++full;
 auto S=S0;
 array<vector<LPair>,3>Q;
 for(int c=0;c<3;c++){
  Physical T;
  for(auto t:universe){U w=0;if(S.K[c].coord(t.x,w)&&!__builtin_parity(w&S.S[c])&&T.insert(t.x))Q[c].push_back(t);}
  if(T.B.size()+1!=S.K[c].B.size())return false;
 }
 for(auto t:universe)if(S.E.B.size()<20&&S.E.insert(t.x))Q[0].push_back(t);
 assert(S.E.B.size()==20);
 vector<ABslot>B;
 for(int h:S.high){
  const auto&t=allH[h].r;B.push_back(slot(LA(t.a,1)^LA(t.u,2),LB(t.v,1)^LB(t.b,2)));
 }
 int j=0;
 for(auto m:L){
  if(m.A&&m.B&&j<2){B.push_back(m.a);B.push_back(m.b);++j;}
  else B.push_back(m.A?m.a:m.b);
 }
 assert(B.size()==12);return build32(Q,B,O);
}
int code_quality(const St360&S){
 int r=0;
 for(int i=0;i<3;i++){
  Physical T;
  for(auto t:universe){U w=0;if(S.K[i].coord(t.x,w)&&!__builtin_parity(w&S.S[i]))T.insert(t.x);}
  r+=int(S.K[i].B.size())-1-int(T.B.size());
 }
 return r;
}
void close(St360&S,const array<vector<int8_t>,3>&M,const vector<int>&order){
 for(int i:order){
  const auto &h=allH[i];int a=M[0][h.tags[0]],b=M[1][h.tags[1]],c=M[2][h.tags[2]];
  if(a<0||b<0||c<0||(a^b^c))continue;
  if(S.E.insert(h.r.z))S.high.push_back(i);
  if(S.high.size()==7)return;
 }
}
struct Candidate{int i;int cost;uint16_t flags;};
bool run(St360 S,const array<Lift,3>&L,int width,int seed,Alg&O){
 mt19937 gen(seed);
 vector<int>order(allH.size());iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),gen);
 auto M0=lookup(S);close(S,M0,order);
 vector<St360>B{S};set<vector<int>> seen;
 for(int layer=0;layer<=7&&!B.empty();layer++){
  vector<pair<double,St360>>Q;
  for(auto&S:B){
    hist[S.high.size()]++;if(synth(S,L,O))return true;if(S.high.size()==7)continue;
    auto M=lookup(S);
    array<vector<Candidate>,4>C;
    int cap=13-int(S.F.B.size());
    if(!cap)continue;
    for(int i:order){
     auto h=allH[i];int a=M[0][h.tags[0]],b=M[1][h.tags[1]],c=M[2][h.tags[2]];
     int cost=(a<0)+(b<0)+(c<0);
     if(!cost||cost>cap)continue;
     int m=(a<0)|(b<0?2:0)|(c<0?4:0);
     int p=(a>0)^(b>0)^(c>0);
     if(C[cost].size()<size_t(cost==1?260:cost==2?140:40))C[cost].push_back({i,cost,uint16_t(m|(p<<3))});
    }
    for(int r=1;r<=3;r++)for(auto [i,cost,f]:C[r]){
     ++nodes;auto h=allH[i];int m=f&7,p=f>>3;auto T=S;bool ok=true;
     for(int c=0;c<3;c++)if(m>>c&1){
      assert(T.K[c].insert(h.r.x[c]));
      if(!T.F.insert(h.r.x[c])||!T.E.insert(h.r.x[c])){ok=false;break;}
     }
     if(!ok||!T.E.insert(h.r.z))continue;++eligible;T.high.push_back(i);
     for(int s=0;s<8;s++)if((s&~m)==0&&__builtin_parity(s)==p){
      auto V=T;
      for(int c=0;c<3;c++)if(s>>c&1)V.S[c]|=1u<<(V.K[c].B.size()-1);
      auto N=lookup(V);close(V,N,order);
      if(synth(V,L,O))return true;
      if(V.high.size()==7&&V.F.B.size()==13)continue;
      auto sig=basis_sig(V);if(!seen.insert(sig).second)continue;
      // The integer terms favor actual usable independent highs and retain spare
      // physical directions; noise deliberately keeps multiple ray families.
      int deficit=code_quality(V);
      if(V.F.B.size()==13&&deficit)continue;
      double noise=double(gen())/4294967296.0;
      double score=4.0*V.high.size()-(0.82*V.F.B.size())-(0.72*deficit)+noise*1.35;
      Q.emplace_back(score,V);
     }
    }
  }
  sort(Q.begin(),Q.end(),[](const auto&a,const auto&b){return a.first>b.first;});
  B.clear();
  for(size_t j=0;j<Q.size()&&j<size_t(width);j++)B.push_back(std::move(Q[j].second));
  ++beams;
  cout<<"layer "<<layer<<" states "<<B.size()<<" pool "<<Q.size()<<" nodes "<<nodes<<" eligible "<<eligible<<" full "<<full;
  if(!B.empty())cout<<" top "<<B[0].high.size()<<" of "<<B[0].F.B.size();
  cout<<endl;
 }
 return false;
}
#ifndef D360_LIBRARY
int main(int argc,char**argv){
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 for(U a=1;a<16;a++)for(U u=1;u<16;u++)if(a!=u)for(U b=1;b<32;b++)for(U v=1;v<32;v++)if(b!=v)
  allH.push_back({{a,b,u,v,{pm(a,b),pm(u,v),pm(a^u,b^v)},pm(a,v)},{tag(a,b),tag(u,v),tag(a^u,b^v)}});
 assert(allH.size()==195300);
 int seed=atoi(argv[1]),width=atoi(argv[2]),mode=atoi(argv[3]);
 U g=1,u=2,v=mode%2?3:4;U b0=1,b1=2,b2=4,b3=mode/2%2?7:8;
 auto lp=[](U a,U b){return LPair{a,b,pm(a,b)};};
 array<vector<LPair>,3>G;
 G[0]={{lp(g,b0),lp(g,b1)}};
 G[1]=mode/4%2?vector<LPair>{lp(g,b2),lp(u,b0),lp(g,b2^b0)}:vector<LPair>{lp(g,b2),lp(u,b0),lp(u,b2)};
 G[2]=mode/8%2?vector<LPair>{lp(g,b3),lp(v,b0),lp(g,b3^b0)}:vector<LPair>{lp(g,b3),lp(v,b0),lp(v,b3)};
 St360 S;
 for(int i=0;i<3;i++)for(auto t:G[i]){
  if(!S.K[i].insert(t.x)||!S.F.insert(t.x)||!S.E.insert(t.x)){
    cout<<"invalid seed geometry "<<mode<<endl;return 0;
  }
  S.S[i]|=1u<<(S.K[i].B.size()-1);
 }
 array<Lift,3>L;
 for(int c=0;c<3;c++){auto [i,j]=others(c);L[c]=mix(c,Cut{0,{},G[i]},Cut{0,{},G[j]});}
 int doubles=0;for(auto a:L){if(!a.A&&!a.B){cout<<"no mixed triangle "<<mode<<endl;return 0;}doubles+=a.A&&a.B;}
 assert(doubles>=2);
 Alg O;
 if(run(S,L,width,seed,O)){
   cout<<"SUCCESS seed "<<seed<<" mode "<<mode<<" rank "<<O.size()<<endl;
   for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
 }
 cout<<"SUMMARY seed "<<seed<<" mode "<<mode<<" width "<<width<<" nodes "<<nodes<<" eligible "<<eligible<<" full "<<full<<" beams "<<beams<<endl;
 for(int i=0;i<8;i++)cout<<"level "<<i<<" count "<<hist[i]<<endl;
}

#endif
