#define D359_LIBRARY
#include "binary425_D359_d19_triangle_from_rank33_palettes.cpp"
#include <fstream>
using TS=array<Physical,3>;
bool rays(const Physical&P,vector<LPair>&R){
 Physical X;for(auto t:universe){U z=0;if(P.coord(t.x,z)){R.push_back(t);X.insert(t.x);}}
 return X.B.size()==P.B.size();
}
struct Pos{
 TS L;vector<ABslot>H;
 vector<LPair>B0,B1,B2;
 uint64_t small=0,bases=0,large=0,shapes=0,mixed=0,opposite=0,options=0,pairs=0,full=0;
 bool run(Alg&O){
  assert(H.size()==7);assert(L[0].B.size()==3&&L[1].B.size()==4&&L[2].B.size()==4);
  assert(rays(L[0],B0)&&rays(L[1],B1)&&rays(L[2],B2));assert(B0.size()==3);
  Physical LL;for(int u=0;u<3;u++)for(U z:L[u].B)LL.insert(z);assert(LL.B.size()==11);
  auto A0=LL;for(auto h:H)assert(A0.insert(h.z));assert(A0.B.size()==18);
  Physical Bs;for(auto u:B0)Bs.insert(u.b);assert(Bs.B.size()==3);
  vector<LPair>SM,LM;
  set<U>large_cosets;
  for(auto u:universe){U z=L[1].rem(u.x);if(!z||!LL.rem(u.x)||!large_cosets.insert(z).second)continue;LM.push_back(u);}
  for(auto p:B0)for(U b=1;b<32;b++)if(Bs.rem(b))SM.push_back({p.a,b,pm(p.a,b)});
  set<U>small_cosets;
  for(auto p:SM){U z=L[0].rem(p.x);if(!small_cosets.insert(z).second||!LL.rem(p.x))continue;++small;
   Physical TT=LL;assert(TT.insert(p.x));Physical S=L[0];assert(S.insert(p.x));Cut G{0,{},{}};
   for(auto u:universe)if(!S.rem(u.x)&&L[0].rem(u.x))G.O.push_back(u);
   assert(G.O.size()==2&&G.O[0].a==G.O[1].a);
   for(auto q:LM){++bases;if(!TT.rem(q.x))continue;++large;Physical J=L[1];assert(J.insert(q.x));
    Cut K{0,{},{}};Physical B;
    for(auto u:universe)if(!J.rem(u.x)){B.insert(u.b);if(L[1].rem(u.x))K.O.push_back(u);}
    if(B.B.size()!=4)continue;++shapes;
    bool different=false;for(auto u:K.O)different|=u.a!=K.O[0].a;if(!different)continue;
    auto M=mix(2,G,K);if(!M.A&&!M.B)continue;++mixed;
    if(M.A&&M.B){++opposite;continue;}
    auto m=M.A?M.a:M.b;
    vector<ABslot>Y;
    for(auto u:G.O)for(auto v:K.O)if(u.a!=v.a&&u.b!=v.b){
     auto h=slot(LA(u.a,1)^LA(v.a,2),LB(v.b,1)^LB(u.b,2));
     if(L[2].rem(h.x[2]))continue;
     // Exact same-leg basis exchange rejects a class that would lower d.
     if(h.a==m.a){auto [w,x]=PB(h.b^m.b);if(!w||!x||w==x)continue;}
     if(h.b==m.b){auto [w,x]=PA(h.a^m.a);if(!w||!x||w==x)continue;}
     Y.push_back(h);++options;
    }
    for(size_t a=0;a<Y.size();a++)for(size_t b=a+1;b<Y.size();b++){
     ++pairs;auto Q=A0;
     if(!Q.insert(Y[a].z^m.z)||!Q.insert(Y[b].z^m.z))continue;++full;
     vector<ABslot>W=H;W.push_back(Y[a]);W.push_back(Y[b]);W.push_back(m);
     return build32({B0,B1,B2},W,O);
    }
   }
  }
  return false;
 }
};
int main(int argc,char**argv){
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 ifstream in(argv[1]);string l;int charts=0;array<uint64_t,8>A{};
 while(getline(in,l))if(l.starts_with("PASS ")){
  vector<string>T;istringstream I(l);string q;while(I>>q)T.push_back(q);
  Pos P;for(int j=0;j<3;j++)assert(P.L[0].insert(pm(1u<<j,1u<<j)));
  int k=2,part=-1;unsigned a=0,b=0;
  while(k<int(T.size())){
   if(T[k]=="FIRST"||T[k]=="SECOND"||T[k]=="THIRD"){
    part++;a=1u<<part;b=a;++k;continue;
   }
   if(T[k]=="COSET"){assert(P.L[1].insert(stoul(T[k+1])));k+=2;continue;}
   if(T[k]=="CLEANRANK"){assert(P.L[2].B.size()==size_t(stoul(T[k+1])));break;}
   U u=stoul(T[k]),v=stoul(T[k+1]);assert(a&&b&&u&&v);
   auto h=slot(LA(a,1)^LA(u,2),LB(v,1)^LB(b,2));assert(h.x[0]==pm(a,b)&&h.x[1]==pm(u,v));
   if(!part)assert(P.L[1].insert(h.x[1]));
   P.L[2].insert(h.x[2]);P.H.push_back(h);k+=2;
  }
  for(auto h:P.H)assert(!P.L[1].rem(h.x[1]));
  ++charts;Alg O;if(P.run(O)){cout<<"EXACT_SUCCESS_TERMS "<<O.size()<<endl;for(auto u:O)cout<<u[0]<<' '<<u[1]<<' '<<u[2]<<'\n';return 0;}
  array<uint64_t,8>R{P.small,P.bases,P.large,P.shapes,P.mixed,P.opposite,P.pairs,P.full};for(int i=0;i<8;i++)A[i]+=R[i];
  cout<<"chart "<<charts<<" small "<<P.small<<" large "<<P.large<<" shape "<<P.shapes<<" mix "<<P.mixed<<" opposite "<<P.opposite<<" options "<<P.options<<" pairs "<<P.pairs<<endl;
 }
 cout<<"SUMMARY "<<charts;for(auto c:A)cout<<' '<<c;cout<<endl;
}
