#define D359_LIBRARY
#include "binary425_D359_d19_triangle_from_rank33_palettes.cpp"
struct Solve455 {
 uint64_t charts=0,signs=0,pass=0,full=0,pre=0;
 map<int,uint64_t>hist;
 bool probe(const array<Physical,3>&L,Alg&O){
  array<vector<LPair>,3>B0;
  array<vector<Cut>,3>C;
  Physical T;
  for(int c=0;c<3;c++){
   for(U x:L[c].B)T.insert(x);
   for(auto t:universe){U v=0;if(L[c].coord(t.x,v))B0[c].push_back(t);}
   for(U s=1;s<(1u<<L[c].B.size());s++){
    Cut Q{s,{},{}};Physical K;
    for(auto t:B0[c]){
      U w=0;assert(L[c].coord(t.x,w));
      if(__builtin_parity(w&s))Q.O.push_back(t);
      else if(K.insert(t.x))Q.B.push_back(t);
    }
    if(K.B.size()+1==L[c].B.size())C[c].push_back(Q);
   }
   if(C[c].empty())return false;
  }
  assert(T.B.size()==13);
  auto H=rectangles(L,B0);
  array<vector<Lift>,3> table;
  for(int c=0;c<3;c++){
   auto [i,j]=others(c);
   for(const auto&A:C[i])for(const auto&B:C[j])table[c].push_back(mix(c,A,B));
  }
  for(size_t a=0;a<C[0].size();a++)for(size_t b=0;b<C[1].size();b++)for(size_t c=0;c<C[2].size();c++){
    ++signs;const auto X=table[0][b*C[2].size()+c],Y=table[1][a*C[2].size()+c],Z=table[2][a*C[1].size()+b];
    if((!X.A&&!X.B)||(!Y.A&&!Y.B)||(!Z.A&&!Z.B))continue;
    int doubles=(X.A&&X.B)+(Y.A&&Y.B)+(Z.A&&Z.B);
    if(doubles!=1)continue;
    ++pass;const auto &G=C[0][a],&J=C[1][b],&K=C[2][c];
    auto T0=T;vector<ABslot>Q,highs; 
    for(const auto&h:H){
     U p=0,q=0,r=0;
     assert(L[0].coord(h.x[0],p)&&L[1].coord(h.x[1],q)&&L[2].coord(h.x[2],r));
     if(__builtin_parity((p&G.s)|((q&J.s)<<8)|((r&K.s)<<16)))continue;
     T0.insert(h.z);
     highs.push_back(slot(LA(h.a,1)^LA(h.u,2),LB(h.v,1)^LB(h.b,2)));
    }
    hist[int(T0.B.size())-13]++;
    if(T0.B.size()!=20)continue;
    ++pre;
    for(const auto&A:{X,Y,Z}){if(A.A)Q.push_back(A.a);if(A.B)Q.push_back(A.b);}
    assert(Q.size()==4);
    E P; U pn=0,inner[3]{3,5,1};
    const array<vector<LPair>,3>Bb{G.B,J.B,K.B};
    for(int h=0;h<3;h++)for(auto t:Bb[h])for(U pp=1;pp<4;pp++)for(U qq=1;qq<4;qq++){
      U j=(pp&1?qq:0)^((pp&2?qq:0)<<2);if(j!=inner[h]&&j!=(inner[h]^9u))continue;
      P.add(dy(LA(t.a,pp),LB(t.b,qq),10),1ull<<pn++);
    }
    assert(P.Q.size()==20);
    for(auto m:Q)P.add(dy(m.a,m.b,10),1ull<<pn++);
    if(P.Q.size()!=24)continue;
    for(auto h:highs){
     auto r=P.Q.size();P.add(dy(h.a,h.b,10),1ull<<pn);
     if(P.Q.size()!=r){Q.push_back(h);++pn;}
     if(P.Q.size()==32)break;
    }
    if(P.Q.size()!=32)continue;
    assert(Q.size()==12);++full;
    return build32(Bb,Q,O);
  }
  return false;
 }
};
