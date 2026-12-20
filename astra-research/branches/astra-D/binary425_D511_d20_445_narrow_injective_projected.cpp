#define D434_LIBRARY
#include "binary425_D434_w7_triangle_narrow_projection.cpp"
#include <sstream>
struct Cut511{U am;};
vector<Cut511> cuts511(const Narrow&N){
 vector<Cut511>C;
 for(U mask=1;mask<16;mask++){
  E P;U am=0;
  for(U j=1;j<16;j++){
   U M=0;for(int z=0;z<4;z++)if(j>>z&1)M^=pm(N.a[z],N.b[z],3);
   auto p=find_if(N.ts.begin(),N.ts.end(),[&](const Tag&t){return pm(t.a,t.b,3)==M;});
   if(p==N.ts.end())continue;
   if(__builtin_parity(mask&j))am|=1u<<p->a;else P.ins(M);
  }
  if(P.r==3)C.push_back({am});
 }
 return C;
}
int main(int argc,char**argv){
 int lo=stoi(argv[1]),hi=stoi(argv[2]),mode=stoi(argv[3]);
 vector<Sub>A,B;vector<U>V;for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 gen(A,V,4);gen(B,V,5);auto T=narrow();vector<vector<Cut511>>C;for(auto&f:T)C.push_back(cuts511(f));
 uint64_t pairs=0,contacts=0;array<uint64_t,16>seen{};
 for(int i=lo;i<int(A.size())&&i<hi;i++){
  const auto&X=A[i];U xa=X.P[0]|X.P[1]|X.P[2];
  for(size_t j=0;j<B.size();j++){
   const auto&Y=B[j];U ya=Y.P[0]|Y.P[1]|Y.P[2];
   if(!(xa&ya))continue;bool y=false;for(int q=0;q<3;q++)y|=X.P[q]&&Y.P[q];if(!y)continue;
   if(X.meet(Y)!=mode)continue;++pairs;
   array<array<U,3>,16>D{};
   for(int q=0;q<3;q++)for(U a=X.P[q];a;a&=a-1)for(U b=Y.P[q];b;b&=b-1){U x=__builtin_ctz(a),y=__builtin_ctz(b);if(x!=y)D[x^y][q]|=1u<<x;}
   for(size_t k=0;k<T.size();k++){
    bool cut=false;for(auto u:C[k])if((u.am&xa)&&(u.am&ya)){cut=true;break;}if(!cut)continue;++contacts;
    E W;for(const auto&t:T[k].ts)for(U p:D[t.a])for(U u=p;u;u&=u-1)W.ins(t.Z[__builtin_ctz(u)]);
    if(W.r<7)continue;++seen[k];cout<<"PASS "<<k<<' '<<i<<' '<<j<<" rank "<<W.r<<'\n';
   }
  }
  if(i%100==99)cout<<"progress "<<i+1<<" pairs "<<pairs<<" contacts "<<contacts<<endl;
 }
 cout<<"SUMMARY mode "<<mode<<" range "<<lo<<' '<<hi<<" pairs "<<pairs<<" contacts "<<contacts;for(size_t k=0;k<T.size();k++)cout<<" case "<<k<<' '<<seen[k];cout<<endl;
}
