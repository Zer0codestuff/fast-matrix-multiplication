#define D376_LIBRARY
#include "binary425_D376_w8_B3_weight4_projected_occupancy.cpp"
struct PSub{
 array<uint64_t,4>M{};array<U,3>P{};array<U,8>b{};
 PSub(array<U,8>L,int d):b(L){
  vector<U> basis;for(U u:L)if(u)basis.push_back(u);assert(int(basis.size())==d);
  for(unsigned i=0;i<1u<<d;i++){U u=0;for(int j=0;j<d;j++)if(i>>j&1)u^=basis[j];M[u>>6]|=1ull<<(u&63);}
  for(U a=1;a<16;a++)for(U q=1;q<4;q++){U u=pm(a,q,2);if(M[u>>6]>>(u&63)&1)P[q-1]|=1u<<a;}
 }
 int intersect(const PSub&Y)const{
  unsigned n=0;for(int j=0;j<4;j++)n+=__builtin_popcountll(M[j]&Y.M[j]);assert(n&&!(n&(n-1)));return __builtin_ctz(n);
 }
};
vector<PSub> project_subspaces(int d){
 vector<PSub>O;
 for(U mask=1;mask<256;mask++)if(__builtin_popcount(mask)==d){
  array<U,8>B{};vector<pair<int,int>>off;
  for(int j=0;j<8;j++)if(mask>>j&1){B[j]=1u<<j;for(int k=0;k<j;k++)if(!(mask>>k&1))off.push_back({j,k});}
  for(U m=0;m<1u<<off.size();m++){
   auto L=B;for(size_t k=0;k<off.size();k++)if(m>>k&1)L[off[k].first]|=1u<<off[k].second;
   PSub P(L,d);E W;
   for(U q=1;q<4;q++)for(U a=P.P[q-1];a;a&=a-1)W.ins(pm(__builtin_ctz(a),q,2));
   if(int(W.r)==d)O.push_back(P);
  }
 }
 return O;
}
struct Diags{U d[3][3]{};};
bool covers(const PSub&A,const PSub&B,Diags&Z,int k){
 const U a0=1u<<k;
 E E0;E0.ins(a0);
 for(U q=0;q<3;q++)for(U a=A.P[q];a;a&=a-1){
  const U p=__builtin_ctz(a);
  if(B.P[q]>>(p^a0)&1){E0.ins(p);Z.d[k][q]|=1u<<p;}
 }
 return E0.r==4;
}
#ifndef D445_LIBRARY
int main(int argc,char**argv){
 int a=stoi(argv[1]),b=stoi(argv[2]),lo=stoi(argv[3]),hi=stoi(argv[4]),write=stoi(argv[5]);int n=a+b-8;
 assert(n>=0&&n<=2);auto A=project_subspaces(a),B=a==b?A:project_subspaces(b);cout<<"ATLAS "<<a<<' '<<b<<' '<<A.size()<<' '<<B.size()<<endl;
 uint64_t pairs=0,passed=0;array<uint64_t,3>count{};
 for(int i=lo;i<int(A.size())&&i<hi;i++){
  for(int j=0;j<int(B.size())&&(a!=b||j<i);j++){
   if(A[i].intersect(B[j])!=n)continue;++pairs;Diags D;bool ok=true;
   for(int k=0;k<3;k++)if(!covers(A[i],B[j],D,k)){++count[k];ok=false;break;}
   if(!ok)continue;++passed;
   if(write)cout<<"PASS "<<i<<' '<<j<<" choices "<<__builtin_popcount(D.d[0][0])+__builtin_popcount(D.d[0][1])+__builtin_popcount(D.d[0][2])<<' '<<__builtin_popcount(D.d[1][0])+__builtin_popcount(D.d[1][1])+__builtin_popcount(D.d[1][2])<<' '<<__builtin_popcount(D.d[2][0])+__builtin_popcount(D.d[2][1])+__builtin_popcount(D.d[2][2])<<'\n';
  }
  if(i%1000==999)cout<<"progress "<<i+1<<" pairs "<<pairs<<" passes "<<passed<<endl;
 }
 cout<<"SUMMARY "<<a<<' '<<b<<" ranges "<<lo<<' '<<hi<<" pairs "<<pairs<<" skips "<<count[0]<<' '<<count[1]<<' '<<count[2]<<" passes "<<passed<<endl;
}

#endif
