#define D434_LIBRARY
#include "binary425_D434_w7_triangle_narrow_projection.cpp"
#include <sstream>
#include <map>
struct Cut512{U s,am,bm;};
vector<Cut512> cuts512(const Narrow&N){
 vector<Cut512>C;
 for(U mask=1;mask<16;mask++){
  E P;U am=0,s=0;
  for(U j=1;j<16;j++){
   U M=0;for(int z=0;z<4;z++)if(j>>z&1)M^=pm(N.a[z],N.b[z],3);
   auto p=find_if(N.ts.begin(),N.ts.end(),[&](const Tag&t){return pm(t.a,t.b,3)==M;});
   if(p==N.ts.end())continue;
   if(__builtin_parity(mask&j)){am|=1u<<p->a;s|=1u<<(p-N.ts.begin());}else P.ins(M);
  }
  if(P.r==3)C.push_back({s,am,0});
 }
 return C;
}
struct PCut{U s,am,bm;array<U,3>P{};};
vector<PCut> projected512(const Sub&X,int d){
 array<U,8>P{},Q{};vector<PCut>C;
 for(int k=0;k<d;k++){
  U a=X.K[k],z=1u<<k;
  while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],z^=Q[j];else{P[j]=a;Q[j]=z;break;}}
 }
 array<array<U,16>,3>coords{};
 for(U q=1;q<=3;q++)for(U s=X.P[q-1];s;s&=s-1){
  U u=__builtin_ctz(s),a=pm(u,q,2),z=0;
  while(a){int j=31-__builtin_clz(a);assert(P[j]);a^=P[j];z^=Q[j];}
  coords[q-1][u]=z;
 }
 for(U f=1;f<1u<<d;f++){
  E T;PCut C0{f,0,0,{}};
  for(U q=1;q<=3;q++)for(U s=X.P[q-1];s;s&=s-1){
   U u=__builtin_ctz(s);
   if(__builtin_parity(coords[q-1][u]&f)){C0.P[q-1]|=1u<<u;C0.am|=1u<<u;C0.bm|=1u<<(q-1);}
   else T.ins(pm(u,q,2));
  }
  if(T.r+1==unsigned(d))C.push_back(C0);
 }
 return C;
}
vector<array<int,6>> orbitGL2(const vector<Sub>&X){
 map<array<uint64_t,4>,int>I;for(size_t i=0;i<X.size();i++)I[X[i].M]=i;
 vector<array<U,4>>maps;for(U a=1;a<4;a++)for(U b=1;b<4;b++)if(a!=b)maps.push_back({0,a,b,a^b});
 vector<array<int,6>>O(X.size());
 for(size_t i=0;i<X.size();i++)for(int k=0;k<6;k++){
  array<uint64_t,4>Z{};
  for(U w=0;w<256;w++)if(X[i].M[w>>6]>>(w&63)&1){
   U v=0;for(int j=0;j<4;j++)v|=maps[k][(w>>(2*j))&3]<<(2*j);
   Z[v>>6]|=1ull<<(v&63);
  }
  assert(I.contains(Z));O[i][k]=I.at(Z);
 }
 return O;
}
int main(int argc,char**argv){
 unsigned lo=stoul(argv[1]),hi=stoul(argv[2]);
 vector<Sub>A,B;vector<U>V;for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 gen(A,V,4);gen(B,V,5);auto T=narrow();vector<vector<Cut512>>C;for(auto&f:T)C.push_back(cuts512(f));
 auto O1=orbitGL2(A),O2=orbitGL2(B);uint64_t norm=0;vector<vector<PCut>>F1,F2;for(auto&a:A)F1.push_back(projected512(a,4));for(auto&b:B)F2.push_back(projected512(b,5));
 uint64_t charts=0,contacts=0,cut=0;array<uint64_t,16>seen{};string s;
 while(getline(cin,s))if(s.starts_with("PASS ")){
  if(++charts<=lo)continue;if(charts>hi)break;int k,i,j;istringstream I(s.substr(5));I>>k>>i>>j;assert(I);
  bool keep=true;for(int z=0;z<6;z++)if(pair{O1[i][z],O2[j][z]}<pair{i,j})keep=false;if(!keep)continue;++norm;
  const auto&X=A[i];const auto&Y=B[j];const auto&N=T[k];
  for(const auto&A1:F1[i])for(const auto&B1:F2[j]){
   if(!(A1.am&B1.am)||!(A1.bm&B1.bm))continue;++contacts;
   for(const auto&m:C[k]){
    if(!(m.am&A1.am)||!(m.am&B1.am))continue;++cut;
    E W;for(size_t z=0;z<N.ts.size();z++){
     const auto a=N.ts[z];
     for(int q=0;q<3;q++)for(U t=X.P[q];t;t&=t-1){U p=__builtin_ctz(t),r=p^a.a;if(!(Y.P[q]>>r&1))continue;
      if(((m.s>>z)^(A1.P[q]>>p)^(B1.P[q]>>r))&1)continue;
      W.ins(a.Z[p]);
     }
    }
    if(W.r<7)continue;++seen[k];cout<<"SIGN "<<k<<' '<<i<<' '<<j<<" cuts "<<m.s<<' '<<A1.s<<' '<<B1.s<<" rank "<<W.r<<'\n';
   }
  }
  if(charts%10000==0)cout<<"progress "<<charts<<" canonical "<<norm<<" contacts "<<contacts<<" cuts "<<cut<<endl;
 }
 cout<<"SUMMARY inputs "<<charts<<" canonical "<<norm<<" contacts "<<contacts<<" cuts "<<cut;for(size_t k=0;k<T.size();k++)cout<<" case "<<k<<' '<<seen[k];cout<<endl;
}
