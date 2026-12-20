#define D434_LIBRARY
#include "binary425_D434_w7_triangle_narrow_projection.cpp"
#include <sstream>
using L=uint64_t;
struct Fm{L m=0;U b=0;Fm operator^(const Fm&h)const{return {m^h.m,b^h.b};}void add(Fm h){m^=h.m;b^=h.b;}};
struct Linear{
 array<Fm,42>P{};int rank=0;
 bool add(Fm f){while(f.m){int i=63-__builtin_clzll(f.m);if(P[i].m)f.add(P[i]);else{P[i]=f;++rank;return true;}}return !f.b;}
};
struct H{U ai,bi,a,b,q,z,i;};
struct R{U a,q,off,id;Fm sig;};
struct Cut{U alpha, am,bm;};
vector<Cut> cuts(const Narrow&N){
 vector<Cut> C;
 for(U f=1;f<16;f++){E L;U a=0,b=0,s=0;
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
struct GaugeSearch{
 const Narrow&N;vector<Cut>C;
 const Sub&A;const Sub&B;Pct FA,FB;
 vector<H> H0,S;
 vector<array<U,3>> commons;
 vector<vector<pair<U,U>>> ghostcut;
 uint64_t subsets=0, ghosttests=0, geom=0, lin0=0, lin1=0, proj=0, viable=0, right=0;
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
 bool finish(E J){
  ++subsets; bool admits=false;for(auto&u:ghostcut)admits|=!u.empty();viable+=admits;
  vector<R>R2;Linear L;U seen=0;int fixed=0;
  for(U i=0;i<S.size();i++){
   const auto&h=S[i];R2.push_back({h.b,h.q,h.bi,i,{}});
   if(fixed<2&&!(seen>>h.q&1)){seen|=1u<<h.q;++fixed;for(U k=0;k<3;k++)assert(L.add({1ull<<(3*i+k),0}));}
  }
  if(!contribute(L,R2,0))return false; ++right;
  bool any=false;
  for(size_t ci=0;ci<C.size();ci++)if(!ghostcut[ci].empty()){
   vector<R>R1;auto c=C[ci];for(U i=0;i<S.size();i++){const auto&h=S[i];R1.push_back({h.a,h.q,0,i,{0,0}});}
   for(U i=0;i<S.size();i++){
    const auto&h=S[i];R1[i].sig={uint64_t(pm(h.b,h.q,2))<<33,c.alpha>>h.i&1};
   }
   for(auto [a,b]:ghostcut[ci]){
    ++ghosttests;
    const U g=pm(a,b,3);if(!J.rem(N.K.rem(g)))continue;++geom;
    auto G0=L;if(!contribute(G0,R1,g))continue;++lin0;
    for(auto M:commons){
     auto G=G0;
     if(!G.add({uint64_t(pm(M[1],M[2],2))<<33,1}))continue;
     R1.push_back({M[0],M[2],0,7,{0,1}});R2.push_back({M[1],M[2],0,7,{}});
     bool z=contribute(G,R1,g)&&contribute(G,R2,0);R1.pop_back();R2.pop_back();
     if(!z)continue;
     ++lin1;any=true;
    }
   }
  }
  return any;
 }
 bool dfs(size_t p,E J){
  if(S.size()==7)return finish(J);
  bool ok=false;
  for(size_t i=p;i+(7-S.size())<=H0.size();i++){
   E Z=J;if(!Z.ins(H0[i].z))continue;
   S.push_back(H0[i]);ok|=dfs(i+1,Z);S.pop_back();
  }
  return ok;
 }
};
int main(int argc,char**argv){
 int da=stoi(argv[1]);unsigned lo=stoul(argv[2]),hi=stoul(argv[3]),verbose=stoul(argv[4]);
 vector<Sub>A,B;vector<U>V;for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 gen(A,V,da);if(da==4)B=A;else gen(B,V,8-da);
 auto T=narrow();array<array<uint64_t,9>,20>res{};
 string s;unsigned n=0;
 while(getline(cin,s))if(s.starts_with("PASS ")){
  int k,i,j;istringstream I(s.substr(5));I>>k>>i>>j;assert(I);if(++n<=lo)continue;if(n>hi)break;
  for(int h=0;h<(da==4?2:1);h++){
   GaugeSearch G(T[k],h?B[j]:A[i],h?A[i]:B[j]);bool ok=G.dfs(0,{});
   bool any=false;for(auto&u:G.ghostcut)any|=!u.empty();array<uint64_t,9>r{G.subsets,G.ghosttests,G.geom,G.lin0,G.lin1,uint64_t(ok),uint64_t(any),G.viable,G.right};
   for(int a=0;a<9;a++)res[k][a]+=r[a];
   if(ok&&verbose)cout<<"LIFT "<<k<<' '<<i<<' '<<j<<' '<<h<<" witness-count "<<G.lin1<<'\n';
  }
  if(n%1000==0)cout<<"progress "<<n<<endl;
 }
 cout<<"SUMMARY "<<da<<" inputs "<<n;
 for(size_t k=0;k<T.size();k++){cout<<" case "<<k;for(auto u:res[k])cout<<' '<<u;}
 cout<<endl;
}
