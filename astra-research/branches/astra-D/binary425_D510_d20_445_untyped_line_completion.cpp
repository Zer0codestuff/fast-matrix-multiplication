#define D434_LIBRARY
#define E E12
#include "binary425_D434_w7_triangle_narrow_projection.cpp"
#undef E
#include "binary425_D455_one_double_triangle_exact.cpp"
#include <sstream>
using L=uint64_t;
struct Fm{L m=0;U b=0;Fm operator^(const Fm&h)const{return {m^h.m,b^h.b};}void add(Fm h){m^=h.m;b^=h.b;}};
struct Linear{
 array<Fm,42>P{};int rank=0;
 bool add(Fm f){while(f.m){int i=63-__builtin_clzll(f.m);if(P[i].m)f.add(P[i]);else{P[i]=f;++rank;return true;}}return !f.b;}
};
struct H{U ai,bi,a,b,q,z,i;};
struct R{U a,q,off,id;Fm sig;};
struct CutL{U alpha, am,bm;};
vector<CutL> cuts(const Narrow&N){
 vector<CutL> C;
 for(U f=1;f<16;f++){E12 L;U a=0,b=0,s=0;
  for(size_t h=0;h<N.ts.size();h++){auto t=N.ts[h];U q=pm(t.a,t.b,3),v=0;for(U j=1;j<16;j++){U w=0;for(int i=0;i<4;i++)if(j>>i&1)w^=pm(N.a[i],N.b[i],3);if(w==q){v=j;break;}}
   assert(v);if(__builtin_parity(v&f)){s|=1u<<h;a|=1u<<t.a;b|=1u<<t.b;}else L.ins(q);
  }
  if(L.r==3)C.push_back({s,a,b});
 }
 return C;
}
vector<U> relations(const vector<R>&V){
 array<U,8>P{},Q{};vector<U>W;
 for(size_t i=0;i<V.size();i++){U x=pm(V[i].a,V[i].q,2),z=1u<<i;
  while(x){int j=31-__builtin_clz(x);if(P[j])x^=P[j],z^=Q[j];else{P[j]=x;Q[j]=z;break;}}
  if(!x)W.push_back(z);
 }
 return W;
}
array<Fm,12> polys(const vector<R>&V,U mask,U ghost){
 array<Fm,12>P{};Fm sg;
 for(U j=mask;j;j&=j-1){
  const auto&t=V[__builtin_ctz(j)];sg.add(t.sig);
  for(int a=0;a<4;a++)if(t.a>>a&1)for(int b=0;b<3;b++)P[3*a+b].add({1ull<<(3*t.id+b),t.off>>b&1});
 }
 for(U g=ghost;g;g&=g-1)P[__builtin_ctz(g)].add(sg);
 return P;
}
bool contribute(Linear&L,const vector<R>&V,U ghost){
 for(U mask:relations(V))for(auto p:polys(V,mask,ghost))if(!L.add(p))return false;
 return true;
}
struct Pct{U am,bm;vector<pair<U,U>> p;};
Pct project(const Sub&X){
 Pct C{};
 for(int q=0;q<3;q++)for(U s=X.P[q];s;s&=s-1){U a=__builtin_ctz(s);C.am|=1u<<a;C.bm|=1u<<q;C.p.push_back({a,U(q+1)});}
 return C;
}
struct Finish510 {
 const Narrow&N;const Sub&A;const Sub&B;const vector<H>&H0;array<U,3>M;
 Solve455 G;Alg O;set<array<array<U,20>,3>>seen;
 uint64_t assignments=0,geometry=0,padded=0,cases=0;
 Finish510(const Narrow&N,const Sub&A,const Sub&B,const vector<H>&H0,array<U,3>M):N(N),A(A),B(B),H0(H0),M(M){}
 using TS=array<Physical,3>;
 array<array<U,20>,3> keys(const TS&T){
  array<array<U,20>,3>K{};for(int u=0;u<3;u++)for(int k=0;k<20;k++)if(T[u].E[k]){
   U x=T[u].E[k];for(int j=k-1;j>=0;j--)if(x>>j&1)x^=K[u][j];K[u][k]=x;
  }
  return K;
 }
 bool fill(TS T,Physical J,Physical P){
  if(!seen.insert(keys(T)).second)return false;
  const int d1=dim(A)+1,d2=dim(B);
  int k=T[1].B.size()<size_t(d1)?1:T[2].B.size()<size_t(d2)?2:0;
  if(!k){assert(J.B.size()==13);++cases;return G.probe(T,O);}
  auto&X=k==1?A:B;set<U>D;
  for(auto u:universe){U q=u.b>>3;if(!q||!(X.P[q-1]>>u.a&1)||!P.rem(u.x))continue;U x=T[k].rem(u.x);if(!D.insert(x).second)continue;
   auto Q=P,W=J;auto T0=T;assert(T0[k].insert(u.x)&&Q.insert(u.x)&&W.insert(u.x));++padded;
   if(fill(T0,W,Q))return true;
  }
  return false;
 }
 static int dim(const Sub&A){int d=0;for(auto u:A.M)d+=__builtin_popcountll(u);assert(d&&!(d&(d-1)));return __builtin_ctz(d);}
 bool run(L w){
  ++assignments;
  TS T;Physical J;
  for(int z=0;z<4;z++){U x=pm(N.a[z],N.b[z]);assert(T[0].insert(x)&&J.insert(x));}
  vector<U>D;
  for(U i=0;i<8;i++){
   U t,b1,b2,w0=U(w>>(3*i)&7),n=0;
   if(i<7){auto h=H0[i];t=h.q;b1=h.a;b2=h.b;n=h.bi;D.push_back(pm(b1,n));}
   else{t=M[2];b1=M[0];b2=M[1];}
   U p=pm(b1,(t<<3)|w0),q=pm(b2,(t<<3)|(w0^n));
   if(T[1].insert(p)&&!J.insert(p))return false;
   if(T[2].insert(q)&&!J.insert(q))return false;
  }
  if(T[1].B.size()>size_t(dim(A)+1)||T[2].B.size()>size_t(dim(B)))return false;
  auto F=J;for(U z:D)if(!F.insert(z))return false;
  ++geometry;return fill(T,J,F);
 }
 bool complete(const Linear&J){
  vector<int> free;for(int i=0;i<24;i++)if(!J.P[i].m)free.push_back(i);assert(free.size()<=24);
  for(unsigned f=0;f<1u<<free.size();f++){
   L x=0;for(U u=f;u;u&=u-1)x|=1ull<<free[__builtin_ctz(u)];
   for(int i=0;i<24;i++)if(J.P[i].m)if((__builtin_parityll(J.P[i].m&x)^J.P[i].b)!=0)x|=1ull<<i;
   if(run(x))return true;
  }
  return false;
 }
};
uint64_t assigns510=0,geom510=0,pad510=0,cases510=0,signs510=0,passes510=0,pre510=0;
struct GaugeSearch{
 const Narrow&N;vector<CutL>C;
 const Sub&A;const Sub&B;Pct FA,FB;
 vector<H> H0,S;
 vector<array<U,3>> commons;
 vector<vector<pair<U,U>>> ghostcut;
 uint64_t subsets=0, ghosttests=0, geom=0, lin0=0, lin1=0;
 GaugeSearch(const Narrow&N,const Sub&A,const Sub&B):N(N),C(cuts(N)),A(A),B(B),FA(project(A)),FB(project(B)){
  Geometry G(A,B);
  for(size_t i=0;i<N.ts.size();i++){auto t=N.ts[i];for(U q=1;q<=3;q++)if(U a=G.Z[q-1][t.a])if(U z=t.Z[a])H0.push_back({t.a,t.b,a,a^t.a,q,z,U(i)});}
  for(auto [a,q]:FA.p)for(auto [b,r]:FB.p)if(q==r)commons.push_back({a,b,q});
  for(auto c:C){vector<pair<U,U>> W;
   if(c.am&FB.am)for(U a=1;a<16;a++)if((c.am&(FA.am|1u<<a))&&((FA.am|1u<<a)&FB.am))
    for(U b=1;b<8;b++)if(c.bm>>b&1){U g=pm(a,b,3);if(N.K.rem(g))W.push_back({a,b});}
   ghostcut.push_back(W);
  }
 }
 bool finish(E12 J){
  ++subsets;
  vector<R>R2,R1;Linear L;U seen=0;int fixed=0;
  bool anycut=false;
  for(auto c:C)if(c.am&FB.am)anycut=true;
  if(!anycut||commons.empty())return false;
  for(U i=0;i<S.size();i++){
   const auto&h=S[i];R1.push_back({h.a,h.q,0,i,{}});R2.push_back({h.b,h.q,h.bi,i,{}});
   if(fixed<2&&!(seen>>h.q&1)){seen|=1u<<h.q;++fixed;for(U k=0;k<3;k++)assert(L.add({1ull<<(3*i+k),0}));}
  }
  E12 K=N.K;for(auto u:J.A)if(u)K.ins(u);assert(K.r==11);U f=0;for(int u=0;u<12;u++)if(K.rem(1u<<u))f|=1u<<u;
  if(!contribute(L,R2,0))return false;
  ++geom;
  bool any=false;
  auto phi=[&](const array<Fm,12>&P)->Fm{Fm T;for(U w=f;w;w&=w-1)T.add(P[__builtin_ctz(w)]);return T;};
  for(auto M:commons){
   auto G=L;
   R1.push_back({M[0],M[2],0,7,{}});R2.push_back({M[1],M[2],0,7,{}});
   bool z=contribute(G,R2,0);vector<array<Fm,12>>W;
   if(z){for(auto m:relations(R1))W.push_back(polys(R1,m,0));}
   R1.pop_back();R2.pop_back();
   if(!z)continue;
   ++lin0;
   for(unsigned mask=0;mask<1u<<W.size();mask++){
    auto H=G;bool ok=true;
    const unsigned j=mask?__builtin_ctz(mask):0;
    for(unsigned u=0;u<W.size()&&ok;u++){
     if(mask>>u&1){if(u==j){auto O=phi(W[u]);O.b^=1;ok&=H.add(O);}
      else{for(int p=0;p<12&&ok;p++)ok&=H.add(W[u][p]^W[j][p]);}
     }else for(auto O:W[u])if(!H.add(O)){ok=false;break;}
    }
    if(ok){
     ++lin1;any=true;Finish510 K(N,A,B,S,M);
     bool found=K.complete(H);
     assigns510+=K.assignments;geom510+=K.geometry;pad510+=K.padded;cases510+=K.cases;signs510+=K.G.signs;passes510+=K.G.pass;pre510+=K.G.pre;
     if(found){cout<<"EXACT_SUCCESS_TERMS "<<K.O.size()<<endl;for(auto u:K.O)cout<<u[0]<<' '<<u[1]<<' '<<u[2]<<'\n';exit(0);}
    }
   }
  }
  return any;
 }
 bool dfs(size_t p,E12 J){
  if(S.size()==7)return finish(J);
  bool ok=false;
  for(size_t i=p;i+(7-S.size())<=H0.size();i++){
   E12 Z=J;if(!Z.ins(H0[i].z))continue;
   S.push_back(H0[i]);ok|=dfs(i+1,Z);S.pop_back();
  }
  return ok;
 }
};
int main(int argc,char**argv){
 int da=stoi(argv[1]);unsigned lo=stoul(argv[2]),hi=stoul(argv[3]),verbose=stoul(argv[4]);
 vector<Sub>A,B;vector<U>V;for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 gen(A,V,da);if(da==4)B=A;else gen(B,V,8-da);
 auto T=narrow();array<array<uint64_t,6>,20>res{};
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 string s;unsigned n=0;
 while(getline(cin,s))if(s.starts_with("PASS ")){
  int k,i,j;istringstream I(s.substr(5));I>>k>>i>>j;assert(I);if(++n<=lo)continue;if(n>hi)break;
  for(int h=0;h<(da==4?2:1);h++){
   GaugeSearch G(T[k],h?B[j]:A[i],h?A[i]:B[j]);bool ok=G.dfs(0,{});
   array<uint64_t,6>r{G.subsets,G.ghosttests,G.geom,G.lin0,G.lin1,uint64_t(ok)};
   for(int a=0;a<6;a++)res[k][a]+=r[a];
   if(ok&&verbose)cout<<"LIFT "<<k<<' '<<i<<' '<<j<<' '<<h<<" witness-count "<<G.lin1<<'\n';
  }
  if(n%1000==0)cout<<"progress "<<n<<endl;
 }
 cout<<"SUMMARY "<<da<<" inputs "<<n;
 for(size_t k=0;k<T.size();k++){cout<<" case "<<k;for(auto u:res[k])cout<<' '<<u;}
 cout<<" assignments "<<assigns510<<" geometry "<<geom510<<" pads "<<pad510<<" cases "<<cases510<<" signs "<<signs510<<" contacts "<<passes510<<" bases7 "<<pre510<<endl;
}
