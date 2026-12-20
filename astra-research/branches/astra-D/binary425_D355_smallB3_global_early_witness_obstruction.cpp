#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
struct X{
 array<U,12>A{};
 bool ins(U a){while(a){int i=31-__builtin_clz(a);if(A[i])a^=A[i];else{A[i]=a;return true;}}return false;}
};
U pm(U a,U b,int n){U r=0;for(int i=0;i<4;i++)if(a>>i&1)r|=b<<(n*i);return r;}
struct Sub {
 array<uint64_t,4> T{};
 array<vector<U>,3> P;
 Sub(const vector<U>&r){
  for(U i=0;i<(1u<<r.size());i++){
   U v=0;for(int j=0;j<(int)r.size();j++)if(i>>j&1)v^=r[j];
   assert(!(T[v/64]>>(v%64)&1));
   T[v/64]|=1ull<<(v%64);
  }
  for(U j=1;j<=3;j++)for(U u=1;u<16;u++){
   U v=pm(u,j,2);if(T[v/64]>>(v%64)&1)P[j-1].push_back(u);
  }
 }
 bool comp(const Sub&v)const{
  return (T[0]&v.T[0])==1&&!(T[1]&v.T[1])&&!(T[2]&v.T[2])&&!(T[3]&v.T[3]);
 }
};
struct D4{
 array<U,12>A{},C{};int n=0;
 bool ins(U a){
  U w=0;
  while(a){
   int i=31-__builtin_clz(a);
   if(A[i]){a^=A[i];w^=C[i];}
   else{A[i]=a;C[i]=w^(1u<<n++);return true;}
  }
  return false;
 }
 U coord(U a)const{
  U w=0;while(a){int i=31-__builtin_clz(a);assert(A[i]);a^=A[i];w^=C[i];}return w;
 }
};
struct S0Opt{U eta;X N;vector<pair<U,U>> outside;};
struct C{
 int id;
 X N;
 vector<pair<U,U>> R;vector<S0Opt> OP;
 uint64_t pl7=0,menu8=0,rank8=0,opp=0,anchor=0;
 array<array<vector<U>,16>,16> SE;
 array<uint64_t,9>h{};
 array<int,16>Ar{},Vr{};
 int maxr=0;
 uint64_t pass=0;
 C(int i,array<U,4>a,array<U,4>b):id(i){
  D4 F;for(int j=0;j<4;j++){assert(N.ins(pm(a[j],b[j],3)));assert(F.ins(pm(a[j],b[j],3)));}
  for(U u=1;u<16;u++)for(U v=1;v<8;v++){
   auto V=N;
   if(!V.ins(pm(u,v,3))){
    R.emplace_back(u,v);
    for(U q=1;q<16;q++)if(q!=u)SE[u][q].push_back(pm(q,v,3));
   }
  }
  for(U e=1;e<16;e++){
   S0Opt O;O.eta=e;int n=0;
   for(auto [a,b]:R){
    if(__builtin_parity(e&F.coord(pm(a,b,3))))O.outside.push_back({a,b});
    else if(O.N.ins(pm(a,b,3)))++n;
   }
   if(n==3)OP.push_back(O);
  }
 }
};
int main(int argc,char**argv){
 vector<U>V;
 for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 vector<Sub>S[2];
 for(int d:{4}){
  set<array<U,8>>Cs;
  auto go=[&](auto&&self,int s,int l,X M)->void{
   if(l==d){
    array<U,8>Z{};
    for(int p=0;p<8;p++)if(M.A[p]){
     U r=M.A[p];for(int q=p-1;q>=0;q--)if(r>>q&1)r^=Z[q];Z[p]=r;
    }
    Cs.insert(Z);return;
   }
   for(int i=s;i+d-l<=45;i++){auto N=M;if(N.ins(V[i]))self(self,i+1,l+1,N);}
  };
  go(go,0,0,X{});
  auto &T=S[0];for(auto C:Cs){vector<U>r;for(U u:C)if(u)r.push_back(u);assert((int)r.size()==d);T.emplace_back(r);}
  cout<<"projected rankone generated "<<d<<"D spaces "<<T.size()<<endl;
 }
 vector<C>A;int id,limit=atoi(argv[1]);array<U,4>a,b;
 while(cin>>id>>a[0]>>a[1]>>a[2]>>a[3]>>b[0]>>b[1]>>b[2]>>b[3])if(id==8||id==9)A.emplace_back(id,a,b);
 assert(A.size()==2);
 uint64_t total=0;
 for(int i=0;i<(int)S[0].size()&&i<limit;i++){
  for(int j=0;j<i;j++)if(S[0][i].comp(S[0][j])){
   total++;
   array<U,16>P{};
   for(int t=0;t<3;t++)for(U u:S[0][i].P[t])for(U v:S[0][j].P[t])P[u^v]|=1u<<u;
   if(!any_of(P.begin(),P.end(),[](U a){return a;}))continue;
   for(auto &c:A){
    auto X0=c.N;int r=0;
    for(U sa=1;sa<16&&r<7;sa++)for(U x=P[sa];x&&r<7;x&=x-1)
     for(U y:c.SE[sa][__builtin_ctz(x)])if(X0.ins(y))r++;
    if(r<7)continue;
    ++c.pl7;
    // Projection S[1] is clean dimension5, S[0] affected dimension3;
    // u comes from clean, reversing the earlier order. This changes
    // diagonals by their own T0 tags modulo T0, but not modulo L0.
    for(int sw=0;sw<2;sw++){
     vector<U>Z;
     for(U t=0;t<3;t++)for(U v:S[0][sw?j:i].P[t])for(U u:S[0][sw?i:j].P[t])
      for(auto [a,b]:c.R)if(a==(u^v))Z.push_back(pm(u,b,3));
     if(Z.size()<8)continue;
     ++c.menu8;
     for(auto &opt:c.OP){
      if(opt.outside.size()!=2||opt.outside[0].first!=opt.outside[1].first)continue;
      U g=opt.outside[0].first;
      const auto &T=S[0][sw?j:i];bool anch=false;
      for(int t=0;t<3;t++)if(find(T.P[t].begin(),T.P[t].end(),g)!=T.P[t].end())anch=true;
      auto E=opt.N;int n=0;for(U z:Z)if(E.ins(z))++n;
      if(n<8)continue;
      ++c.rank8;
      bool ok=false;
      for(auto [a,b]:opt.outside)for(U u=1;u<16;u++)if(u!=a){
       auto F=E;if(F.ins(pm(u,b,3))){ok=true;break;}
      }
      if(ok){++c.opp;if(anch)++c.anchor;}
     }
    }
   }
  }
 }
 cout<<"complete complement-pair count "<<total<<endl;
 for(auto&c:A)cout<<"case "<<c.id<<" base7 "<<c.pl7<<" menu>=8 "<<c.menu8<<" diag8 "<<c.rank8<<" mixed complement "<<c.opp<<" and nonzero anchor admitted "<<c.anchor<<endl;
}
