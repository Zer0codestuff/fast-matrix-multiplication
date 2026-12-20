#define main d529_main
#include "binary425_D529_width3_trace_graph.cpp"
#undef main
#include <map>
#include <bitset>
#include <set>
#include <regex>
#include <string>
using W=uint64_t;

struct E20{array<U,20>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}U rem(U a)const{for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j];return a;}};
U dy(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(5*j);return z;}
U pi(U t){U z=0;for(int i=0;i<4;i++){z|=((t>>(5*i+3))&1)<<i;z|=((t>>(5*i+4))&1)<<(4+i);}return z;}
array<U,8> rref(array<U,8>R){for(int j=0;j<8;j++)if(R[j])for(int i=j+1;i<8;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
U lift(const array<U,8>&X,U y){U z=0;for(;y;y&=y-1)z^=X[__builtin_ctz(y)];return z;}
W key(U a,U b){return W(a)|(W(b)<<20);}


struct St534{uint64_t dual=0,pairs=0,linepass=0,traceorient=0,pre8=0,read=0,charts=0,catcut=0,trace=0,low=0,wrong=0,geom=0,hn=0,h8=0,mn=0,ok=0;array<uint64_t,3> types{},passing{};};
struct Atom { U x,c,y,d,q,f,ty; };
struct C2{
 array<U,2>p{},w{};
 E20 l;
 bool add(U f,U x,E20&R,const E20&L){
  while(f){int k=31-__builtin_clz(f);if(p[k]){f^=p[k];x^=w[k];}else{p[k]=f;w[k]=x;return true;}}
  assert(!L.rem(x));
  if(!l.rem(x))return true;if(!R.rem(x))return false;l.ins(x);R.ins(x);return true;
 }
};
struct Three{
 array<C2,3>C;E20 R;
 bool add(const Atom&z,const E20&L){return C[0].add(z.f,z.x,R,L)&&C[1].add(z.f,z.c,R,L)&&C[2].add(z.f,z.y,R,L);}
};


struct Lift{
 const E20&LT,&L;St534&S;
 vector<Atom>H;array<vector<Atom>,4>M;
 Lift(const E20&LT,const E20&L,St534&S):LT(LT),L(L),S(S){}
 void mixed(U i,Three C){
  ++S.mn;
  if(i==4){++S.ok;if(S.ok<=25)cout<<"FIBER "<<S.charts<<' '<<S.low<<" rank "<<C.R.r<<endl;return;}
  for(Atom a:M[i]){Three R=C;if(R.add(a,L))mixed(i+1,R);}
 }
 void high(size_t i,const E20&D,Three C){
  ++S.hn;if(D.r==20){++S.h8;mixed(0,C);return;}
  if(H.size()-i < (size_t)(20-D.r))return;
  E20 possible=D;for(size_t j=i;j<H.size();j++)possible.ins(H[j].d);if(possible.r<20)return;
  for(size_t j=i;j<H.size();j++){
   E20 R=D;R.ins(H[j].d);if(R.r==D.r)continue;
   Three V=C;if(!V.add(H[j],L))continue;
   high(j+1,R,V);
  }
 }
};
W tri(U a,U b,U c){return W(a)|(W(b)<<20)|(W(c)<<40);}
void test(const E20&L,const E20&LT,const vector<array<U,2>>&C,const vector<Atom>&H,St534&S){
  ++S.low;array<U,4>T{};
  for(auto [a,b]:C){U z=L.rem(dy(a,b));if(!z)continue;if(!T[1])T[1]=z;else if(!T[2]&&z!=T[1])T[2]=z;}
  assert(T[1]&&T[2]);T[3]=T[1]^T[2];
  auto tp=[&](U x){for(int s=0;s<4;s++)if(T[s]==x)return s;assert(false);return -1;};
  array<U,4>N0{};for(auto [a,b]:C)++N0[tp(L.rem(dy(a,b)))];
  int doubled=0;for(U f=1;f<=3;f++)if(N0[f]>=2)++doubled;if(doubled<2)return;
  struct G0{array<vector<Atom>,2>P;U t=0;};
  map<W,G0>M;
  for(auto [a,b]:C){const U t=L.rem(dy(a,b));if(!t||N0[tp(t)]<2)continue;
    for(U c=1;c<32;c++)if(c!=b){U X=dy(a,c),Y=dy(a,b^c),x=L.rem(X),y=x^t;W k=key(x,y);M[k].t=t;M[k].P[0].push_back({X,0,Y,0,0,0,0});}
    for(U c=1;c<16;c++)if(c!=a){U X=dy(c,b),Y=dy(a^c,b),x=L.rem(X),y=x^t;W k=key(x,y);M[k].t=t;M[k].P[1].push_back({X,0,Y,0,0,0,1});}
  }
  vector<pair<W,G0>>X;for(auto &[k,F]:M)if(!F.P[0].empty()&&!F.P[1].empty())X.push_back({k,F});
  if(X.size()<2)return;
  map<W,vector<Atom>>HM;
  for(Atom a:H)HM[tri(L.rem(a.x),L.rem(a.c),L.rem(a.y))].push_back(a);
  for(auto &[p,A]:X)for(auto &[q,B]:X)if(A.t!=B.t){
   const U p0=p&((1u<<20)-1),p1=p>>20,q0=q&((1u<<20)-1),q1=q>>20;
   const U d=LT.rem(p0),e=LT.rem(q0);
   if(!d||!e||d==e)continue;const U mode=1;++S.wrong;++S.types[mode];
   const W z=tri(0,p0,p1),w=tri(q0,0,q1);array<W,4>K{0,z,w,z^w};
   E20 Y=LT;vector<Atom>G;
   for(U j=0;j<4;j++){
    // The full-soft-atlas coverage with independent d,e is only guaranteed if
    // none of the actual highs use the fourth flag. Test that exact subcase.
    if(mode==2&&j==3)continue;
    auto it=HM.find(K[j]);if(it==HM.end())continue;
    for(Atom a:it->second){a.f=j;Y.ins(a.d);G.push_back(a);}
   }
   if(Y.r<20)continue;++S.geom;++S.passing[mode];
   Lift D(LT,L,S);D.H.swap(G);
   for(U i=0;i<2;i++){
    for(Atom a:A.P[i]){a.f=1;swap(a.x,a.c);D.M[i].push_back(a);}
    for(Atom a:B.P[i]){a.f=2;D.M[i+2].push_back(a);}
   }
   D.high(0,LT,Three{});
  }
}
array<U,20> rref20(array<U,20>R){for(int j=0;j<20;j++)if(R[j])for(int i=j+1;i<20;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
void sub(size_t i,const vector<U>&Z,E20 L,set<array<U,20>>&S){
 if(L.r==10){S.insert(rref20(L.P));return;}
 if(Z.size()-i < (size_t)(10-L.r))return;
 for(size_t j=i;j<Z.size();j++)if(L.rem(Z[j])){
  E20 R=L;R.ins(Z[j]);bool ok=true;
  for(size_t u=0;u<j;u++)if(L.rem(Z[u])&&!R.rem(Z[u])){ok=false;break;}
  if(ok)sub(j+1,Z,R,S);
 }
}


using BM=bitset<256>;
using AM=bitset<128>;
struct Dual{ AM A;array<BM,4>M{};BM U0; };
void chart(const E20&L14,const vector<array<U,2>>&Catalogue,St534&S){
  const auto&C=Catalogue;
  ++S.charts;if(C.size()<16){++S.catcut;return;}assert(C.size()<=128);
  vector<U>Z;vector<Atom>topH;array<U,20>I{};
  U k=0;for(U i=0;i<20;i++)if(L14.P[i])I[i]=1u<<k++;
  assert(k==14);
  vector<U>V;
  for(auto [a,b]:C){
   U v=dy(a,b),z=0;Z.push_back(v);
   for(int i=19;i>=0;i--)if(v>>i&1)v^=L14.P[i],z^=I[i];assert(!v);V.push_back(z);
  }
  map<array<U,2>,U>ind;for(U i=0;i<C.size();i++)ind[C[i]]=i;
  vector<array<U,3>>Lines;vector<U>diag;
  struct ProjectedHigh { U x,c,y,u,v; }; // atom indices, clean quotient, clean-span coordinates
  vector<ProjectedHigh>PH;
  array<U,20>Dbit{};for(U i=0,k0=0;i<20;i++)if(!L14.P[i])Dbit[i]=1u<<k0++;
  array<vector<array<U,3>>,2>splits;
  for(U i=0;i<C.size();i++)for(U j=i+1;j<C.size();j++){
   auto [a,b]=C[i];auto [u,v]=C[j];
   if(a!=u&&b!=v)continue;
   array<U,2> trace=(a==u)?array<U,2>{a,b^v}:array<U,2>{a^u,b};
   auto it=ind.find(trace);assert(it!=ind.end());
   splits[a!=u].push_back({i,j,it->second});
  }
  for(size_t i=0;i<C.size();i++)for(size_t j=0;j<C.size();j++)if(i!=j){
   auto [a,b]=C[i];auto [u,v]=C[j];if(a==u||b==v)continue;
   auto f=ind.find({a^u,b^v});if(f==ind.end())continue;
   U Y=dy(a^u,b^v);assert(!L14.rem(Y));
   const U Hdiag=dy(a,v);
   topH.push_back({dy(a,b),dy(u,v),Y,Hdiag,0,0,0});
   U xx=Hdiag,zz=0,tt=0;
   for(int h=19;h>=0;h--)if(xx>>h&1){
    if(L14.P[h])xx^=L14.P[h],zz^=I[h];else tt^=Dbit[h];
   }
   PH.push_back({U(i),U(j),f->second,tt,zz});
   if(i<j&&j<f->second){if(U d=L14.rem(Hdiag)){Lines.push_back({U(i),U(j),f->second});diag.push_back(d);}}
  }
  assert(Lines.size()<256&&Lines.size()>=6);
  auto full6=[&](const BM&M){E20 P;for(U u=0;u<Lines.size();u++)if(M.test(u)){P.ins(diag[u]);if(P.r==6)return true;}return false;};
  vector<Dual>Q(1u<<14);vector<U>M;
  for(U f=1;f<(1u<<14);f++){
   auto &D=Q[f];
   for(U j=0;j<V.size();j++)if(!__builtin_parity(f&V[j]))D.A.set(j);
   if(D.A.count()<14)continue;
   for(U j=0;j<Lines.size();j++){
    U m=0;for(int u=0;u<3;u++)m|=__builtin_parity(f&V[Lines[j][u]])<<u;
    switch(m){case 0:D.M[0].set(j);break;case 6:D.M[1].set(j);break;case 5:D.M[2].set(j);break;case 3:D.M[3].set(j);break;}
   }
   D.U0=D.M[0]|D.M[1]|D.M[2]|D.M[3];if(D.U0.count()<6||!full6(D.U0))continue;
   M.push_back(f);
  }
  S.dual+=M.size();
  for(size_t i=0;i<M.size();i++)for(size_t j=i+1;j<M.size();j++){
   const U p=M[i],q=M[j];if(q>=(p^q))continue;
   const auto &A=Q[p],&B=Q[q];AM CM=A.A&B.A;
   if(CM.count()<14)continue;++S.pairs;
   BM z=A.U0&B.U0;if(z.count()<6||!full6(z))continue;
   BM excl[3]={z&A.M[0]&~B.M[0],z&B.M[0]&~A.M[0],(A.M[1]&B.M[1])|(A.M[2]&B.M[2])|(A.M[3]&B.M[3])};
   bool ok=false;for(const BM&x:excl){BM u=z&~x;if(u.count()>=6&&full6(u)){ok=true;break;}}
   if(!ok)continue;++S.linepass;
   // Necessary actual same-A and same-B splits on two independent
   // ghost directions, with different literal traces in each doubled flag.
   array<array<AM,4>,2> splittrace;
   for(U e=0;e<2;e++)for(auto [i,j,t]:splits[e]){
    if(!CM.test(t)||CM.test(i))continue;
    const U f=__builtin_parity(p&V[i])+2*__builtin_parity(q&V[i]);
    assert(f&&f==__builtin_parity(p&V[j])+2*__builtin_parity(q&V[j]));
    splittrace[e][f].set(t);
   }
   array<bool,4> good{};U ngood=0;
   for(U f=1;f<4;f++){
    good[f]=splittrace[0][f].any()&&splittrace[1][f].any()&&
         (splittrace[0][f]|splittrace[1][f]).count()>=2;
    ngood+=good[f];
   }
   if(ngood<2)continue;++S.traceorient;
   array<U,128> atomflag{};
   for(U i=0;i<Z.size();i++)atomflag[i]=__builtin_parity(p&V[i])+2*__builtin_parity(q&V[i]);
   struct E8{
    array<U,8>b{};U r=0;
    void ins(U x){while(x){int i=31-__builtin_clz(x);if(b[i])x^=b[i];else{b[i]=x;++r;break;}}}
   };
   array<E8,64>R0;
   for(const auto&h:PH){
    U a=atomflag[h.x],b=atomflag[h.c],c=atomflag[h.y];if((a^b)!=c)continue;
    U d=h.u+(__builtin_parity(p&h.v)<<6)+(__builtin_parity(q&h.v)<<7);
    R0[a+(b<<2)+(c<<4)].ins(d);
   }
   bool pre=false;
   for(U a=1;a<4;a++)for(U b=1;b<4;b++)if(a!=b&&good[a]&&good[b]){
    E8 K;U pp=(a<<2)|(a<<4),qq=b|(b<<4);
    for(U q:{0u,pp,qq,pp^qq})for(U x:R0[q].b)K.ins(x);
    if(K.r==8)pre=true;
   }
   if(!pre)continue;++S.pre8;
   E20 LT;vector<array<U,2>>D;vector<U>B0;
   for(U a=0;a<Z.size();a++)if(CM.test(a)){LT.ins(Z[a]);D.push_back(Catalogue[a]);B0.push_back(Z[a]);}
   if(LT.r!=12)continue;++S.trace;
   vector<Atom>H;E20 P=LT;
   for(Atom a:topH){
    U r=LT.rem(a.d);if(!r||LT.rem(a.x^a.c^a.y))continue;
    H.push_back(a);P.ins(a.d);
   }
   assert(P.r==20);
   set<array<U,20>>W0;sub(0,B0,E20{},W0);
   for(auto R:W0){E20 L;L.P=R;L.r=10;test(L,LT,D,H,S);}
  }
  if(S.charts%4==0)cout<<"progress read "<<S.read<<" unique "<<S.charts<<" dual "<<S.dual<<" pairs "<<S.pairs<<" linepass "<<S.linepass<<" orient "<<S.traceorient<<" trace "<<S.trace<<" pre8 "<<S.pre8<<" old "<<S.low<<" flags "<<S.wrong<<" geom "<<S.geom<<" hnodes "<<S.hn<<" h8 "<<S.h8<<" mixednodes "<<S.mn<<" survive "<<S.ok<<endl;
}
int main(){
 St534 S;string line;regex get("([0-9]+),([0-9]+)");set<array<U,20>>seen;
 while(getline(cin,line)){
  if(!line.starts_with("CLEAN14 "))continue;++S.read;
  auto X=line.substr(line.find(" ATOMS")+6);vector<array<U,2>>C;E20 L;
  for(sregex_iterator i(X.begin(),X.end(),get),j;i!=j;i++){
   U a=stoul((*i)[1]),b=stoul((*i)[2]);C.push_back({a,b});L.ins(dy(a,b));
  }
  assert(L.r==14);if(!seen.insert(rref20(L.P)).second)continue;
  chart(L,C,S);
 }
 cout<<"SUMMARY read "<<S.read<<" unique "<<S.charts<<" catcut "<<S.catcut<<" dual "<<S.dual<<" pairs "<<S.pairs<<" linepass "<<S.linepass<<" orient "<<S.traceorient<<" trace "<<S.trace<<" pre8 "<<S.pre8<<" old "<<S.low<<" flagpairs "<<S.wrong<<" geom "<<S.geom<<" hnodes "<<S.hn<<" h8 "<<S.h8<<" mixednodes "<<S.mn<<" survive "<<S.ok<<endl;
}
