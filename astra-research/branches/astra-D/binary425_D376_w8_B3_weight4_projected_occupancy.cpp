#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <set>
using namespace std;using U=uint32_t;
U pm(U a,U b,int n){U r=0;for(int i=0;i<4;i++)if(a>>i&1)r|=b<<(n*i);return r;}
struct E{
 array<U,12>A{};unsigned r=0;
 bool ins(U a){while(a){int i=31-__builtin_clz(a);if(A[i])a^=A[i];else{A[i]=a;++r;return true;}}return false;}
 U rem(U x)const{for(int i=11;i>=0;i--)if((x>>i&1)&&A[i])x^=A[i];return x;}
};
struct Sub{
 array<uint64_t,4>M{};array<U,3>P{};array<U,5>K{};
 Sub(array<U,8>b,int dim){int z=0;for(U u:b)if(u)K[z++]=u;assert(z==dim);
  for(U i=0;i<(1u<<dim);i++){U v=0;for(int j=0;j<dim;j++)if(i>>j&1)v^=K[j];M[v/64]|=1ull<<(v%64);}
  for(U d=1;d<=3;d++)for(U a=1;a<16;a++){U u=pm(a,d,2);if(M[u/64]>>(u%64)&1)P[d-1]|=1u<<a;}
 }
 int meet(const Sub&o)const{
  uint64_t z=(M[0]&o.M[0])^1,w=M[1]&o.M[1],x=M[2]&o.M[2],y=M[3]&o.M[3];
  int cnt=__builtin_popcountll(z)+__builtin_popcountll(w)+__builtin_popcountll(x)+__builtin_popcountll(y);
  if(!cnt)return 0;if(cnt>1)return 2;
  for(int d=0;d<3;d++)if(P[d]&o.P[d])return 1;
  return 3;
 }
};
void gen(vector<Sub>&O,const vector<U>&V,int d){set<array<U,8>>K;
 auto dfs=[&](auto&&self,int s,E F)->void{
  if(F.r==unsigned(d)){array<U,8>k{};for(int i=0;i<8;i++)if(F.A[i]){k[i]=F.A[i];for(int j=i-1;j>=0;j--)if(k[i]>>j&1)k[i]^=k[j];}K.insert(k);return;}
  for(int i=s;i+d-int(F.r)<=int(V.size());i++){auto G=F;if(G.ins(V[i]))self(self,i+1,G);}
 };
 dfs(dfs,0,E{});for(auto t:K)O.emplace_back(t,d);
}
using Vec=array<array<vector<U>,3>,4>;
struct C{
 array<U,4>a,b{1,2,4,7};E K;
 array<array<U,16>,4>Z{};
 array<uint64_t,5>hist{};
 C(array<U,4>A):a(A){for(int i=0;i<4;i++)assert(K.ins(pm(a[i],b[i],3)));for(int i=0;i<4;i++)for(U x=1;x<16;x++)Z[i][x]=K.rem(pm(x,b[i],3));}
 bool dfs(int k,const Vec&V,E R){
  if(k==4){assert(R.r==8);return true;}
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)for(U p:V[k][i])for(U q:V[k][j]){
   auto S=R;if(S.ins(p)&&S.ins(q)&&dfs(k+1,V,S))return true;
  }
  return false;
 }
 bool check(const Sub&X,const Sub&Y){
  Vec D;E all;
  for(int k=0;k<4;k++){
   int dn=0;
   for(int j=0;j<3;j++){
    const size_t old=D[k][j].size();
    for(U p=X.P[j];p;p&=p-1){U a0=__builtin_ctz(p),a1=a0^a[k];if(!(Y.P[j]>>a1&1))continue;
     U z=Z[k][a0];if(!z)continue;
     D[k][j].push_back(z);all.ins(z);
    }
    dn+=old!=D[k][j].size();
   }
   if(dn<2){++hist[0];return false;}
  }
  if(all.r<8){++hist[1];return false;}
  if(!dfs(0,D,E{})){++hist[2];return false;}
  ++hist[3];return true;
 }
};
#ifndef D376_LIBRARY
int main(int argc,char**argv){
 string mode=argv[1];int da=mode[0]-'0',db=mode[1]-'0',need=mode[2]-'0';
 int lo=atoi(argv[2]),hi=atoi(argv[3]);vector<Sub>A,B;vector<U>V;
 for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 gen(A,V,da);if(da==db)B=A;else gen(B,V,db);
 cout<<"ATLAS "<<da<<' '<<db<<" sizes "<<A.size()<<' '<<B.size()<<endl;
 array<C,3>F{C({1,2,4,8}),C({1,2,3,4}),C({1,2,4,7})};
 uint64_t pairs=0;
 for(int i=lo;i<int(A.size())&&i<hi;i++){
  for(int j=0;j<int(B.size())&&(da!=db||j<i);j++){
   if(A[i].meet(B[j])!=need)continue;++pairs;
   // The two active input-side projections can be interchanged in the high diagonal since both representatives agree modulo L'.
   // For an unequal-dimensional pair we do NOT use this to prune: test both orders to make the relaxation explicit.
   for(int k=0;k<3;k++){
    if(F[k].check(A[i],B[j]))cout<<"PASS "<<k<<' '<<i<<' '<<j<<" 0"<<'\n';
    if(da!=db&&F[k].check(B[j],A[i]))cout<<"PASS "<<k<<' '<<i<<' '<<j<<" 1"<<'\n';
   }
  }
  if(i%1000==999)cout<<"progress "<<i+1<<" pairs "<<pairs<<" pass "<<F[0].hist[3]<<' '<<F[1].hist[3]<<' '<<F[2].hist[3]<<endl;
 }
 cout<<"SUMMARY "<<mode<<" inputs "<<lo<<' '<<hi<<" pairs "<<pairs;
 for(int k=0;k<3;k++)cout<<" case "<<k<<' '<<F[k].hist[0]<<' '<<F[k].hist[1]<<' '<<F[k].hist[2]<<' '<<F[k].hist[3];cout<<endl;
}

#endif
