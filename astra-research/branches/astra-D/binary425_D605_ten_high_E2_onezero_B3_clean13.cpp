#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <regex>
#include <set>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,21>P{};int r=0;
 void ins(U x){while(x){U j=31-__builtin_clz(x);assert(j<21);if(P[j])x^=P[j];else{P[j]=x;++r;return;}}}
 U rem(U x)const{for(int j=20;j>=0;j--)if(x>>j&1)x^=P[j];return x;}
};
U pm(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
array<U,21> rref(array<U,21>R){for(U j=0;j<20;j++)if(R[j])for(U i=j+1;i<20;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
struct St{uint64_t raw=0,unique=0,lines=0,duals=0,pairs=0,tens=0,rank7=0,hyper=0,rank10=0;};
struct D{W A=0;array<W,4>M{};W good=0;};
void test(const E&LT,const vector<array<U,2>>&C,St&S){
 ++S.unique;assert(C.size()<=64);array<U,21>I{};U k=0;
 for(U i=0;i<20;i++)if(LT.P[i])I[i]=1u<<k++;
 assert(k==13);
 vector<U>V,Z;map<array<U,2>,U>Ind;
 for(auto [a,b]:C){
  U x=pm(a,b),z=0;Ind[{a,b}]=V.size();Z.push_back(x);
  for(int j=19;j>=0;j--)if(x>>j&1)x^=LT.P[j],z^=I[j];assert(!x);V.push_back(z);
 }
 vector<array<U,3>>H;vector<U>diag;
 for(U i=0;i<C.size();i++)for(U j=i+1;j<C.size();j++){
  auto [a,b]=C[i];auto [u,v]=C[j];if(a==u||b==v)continue;
  auto it=Ind.find({a^u,b^v});if(it!=Ind.end()&&it->second>j){H.push_back({i,j,it->second});diag.push_back(LT.rem(pm(a,v)));}
 }
 if(H.size()<10)return;++S.lines;assert(H.size()<=64);
 auto r7=[&](W H){E P;for(W z=H;z;z&=z-1)P.ins(diag[__builtin_ctzll(z)]);return P.r==7;};
 vector<D>Q(1u<<13);vector<U>M;
 for(U p=1;p<(1u<<13);p++){
  auto &T=Q[p];for(U j=0;j<V.size();j++)if(!__builtin_parity(p&V[j]))T.A|=1ull<<j;
  if(__builtin_popcountll(T.A)<11)continue;
  for(U j=0;j<H.size();j++){
   U r=0;for(U k=0;k<3;k++)r|=__builtin_parity(p&V[H[j][k]])<<k;
   if(!r)T.M[0]|=1ull<<j;else if(!(r&(r-1)))T.M[__builtin_ctz(r)+1]|=1ull<<j;
  }
  T.good=T.M[0]|T.M[1]|T.M[2]|T.M[3];if(__builtin_popcountll(T.good)<10||!r7(T.good))continue;
  M.push_back(p);
 }
 S.duals+=M.size();
 for(size_t i=0;i<M.size();i++)for(size_t j=i+1;j<M.size();j++){
  U f=M[i],g=M[j];const auto &A=Q[f],&B=Q[g];W ids=A.A&B.A;
  if(__builtin_popcountll(ids)<11)continue;++S.pairs;
  W cle=A.M[0]&B.M[0],dirt=(A.good&~A.M[0])&(B.good&~B.M[0]);
  for(U i=1;i<4;i++)dirt&=~(A.M[i]&B.M[i]);
  W elig=cle|dirt;if(__builtin_popcountll(elig)<10)continue;++S.tens;if(!r7(elig))continue;++S.rank7;
  E L;for(W z=ids;z;z&=z-1)L.ins(Z[__builtin_ctzll(z)]);if(L.r!=11)continue;++S.hyper;
  E raw[2];
  for(W z=cle;z;z&=z-1){
   auto T=H[__builtin_ctzll(z)];raw[0].ins(L.rem(pm(C[T[0]][0],C[T[1]][1])));raw[1]=raw[0];
  }
  for(W z=dirt;z;z&=z-1){
   auto T=H[__builtin_ctzll(z)];U a=3,b=3,c=3;
   for(U j=0;j<3;j++){
    U t=(__builtin_parity(V[T[j]]&f))|(__builtin_parity(V[T[j]]&g)<<1);
    if(t==0)c=T[j];else if(t==1)a=T[j];else if(t==2)b=T[j];else assert(false);
   }assert(a!=b&&b!=c&&a!=c);
   // a or b may have catalogue index 3; distinctness with c is the actual guard.
   raw[0].ins(L.rem(pm(C[a][0],C[c][1]))|(1u<<20));
   raw[1].ins(L.rem(pm(C[b][0],C[c][1]))|(1u<<20));
  }
  for(U h=0;h<2;h++)if(raw[h].r>=10){assert(raw[h].r==10);++S.rank10;cout<<"RAW10 stripe "<<S.unique<<" dual "<<f<<' '<<g<<" orientation "<<h<<'\n';}
 }
 if(S.unique%128==0)cout<<"progress raw "<<S.raw<<" unique "<<S.unique<<" lines "<<S.lines<<" dual "<<S.duals<<" pairs "<<S.pairs<<" tens "<<S.tens<<" rank7 "<<S.rank7<<" hyper "<<S.hyper<<" rank10 "<<S.rank10<<endl;
}
int main(){
 St S;string line;regex get("([0-9]+),([0-9]+)");set<array<U,21>>seen;
 while(getline(cin,line)){
  if(!line.starts_with("CLEAN13 "))continue;++S.raw;
  auto X=line.substr(line.find(" ATOMS")+6);vector<array<U,2>>C;E L;
  for(sregex_iterator i(X.begin(),X.end(),get),j;i!=j;i++){
   U a=stoul((*i)[1]),b=stoul((*i)[2]);C.push_back({a,b});L.ins(pm(a,b));
  }
  assert(L.r==13);if(!seen.insert(rref(L.P)).second)continue;
  test(L,C,S);
 }
 cout<<"SUMMARY raw "<<S.raw<<" unique "<<S.unique<<" lines "<<S.lines<<" dual "<<S.duals<<" pairs "<<S.pairs<<" tens "<<S.tens<<" rank7 "<<S.rank7<<" hyper "<<S.hyper<<" rank10 "<<S.rank10<<endl;
}
