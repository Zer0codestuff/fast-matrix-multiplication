#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std; using U=uint32_t;
struct E{array<U,8>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}};
const U v[4]={1,2,4,7};
using AT=array<array<U,4>,4>;
using Vec=array<U,4>;
vector<array<U,2>> A[4];
vector<Vec> B;
U val[4][16][4][4];
U bm[4][16][32];
void setup(){
 for(int i=0;i<4;i++)for(U a=1;a<16;a++)if(!(a>>i&1))for(U b=1;b<16;b++)if(!(b>>i&1)&&a!=b)A[i].push_back({a,b});
 vector<U> c[4];
 for(int i=0;i<4;i++)for(U b=0;b<8;b++)if(b<(b^v[i]))c[i].push_back(b);
 for(U b:c[1])if(b<min(b^v[0],b^v[0]^v[1]))for(U x:c[2])for(U y:c[3])B.push_back({0,b,x,y});
 assert(B.size()==32);
 for(U j=0;j<4;j++)for(U I=1;I<16;I++)for(U c=0;c<8;c++)if(c!=0){
  // reserved
 }
 for(U j=0;j<4;j++)for(U o=0;o<8;o++)for(U s=0;s<32;s++){
  U mask=0;for(U c=0;c<8;c++)if((c^B[s][j]^o)==0||(c^B[s][j]^o)==v[j])mask|=1u<<c;
  bm[j][o][s]=mask;
 }
}
array<U,4> ou(const Vec&a,U I){
 array<U,4>X{};
 for(int i=0;i<4;i++)if(I>>i&1)for(int j=0;j<4;j++)if(a[i]>>j&1)X[j]^=v[i];
 return X;
}
struct St{uint64_t charts=0,base=0,after=0,ok=0;array<uint64_t,10>pre{},real{};};
using Menu=vector<pair<U,array<U,4>>>;
U good(const Menu&X,U theta){
 U Z=0;
 for(const auto &[I,c]:X){
  U mask=255;for(int j=0;j<4;j++)if(I>>j&1)mask &= bm[j][c[j]][theta];
  if(mask)Z|=1u<<I;
 }
 return Z;
}
U proj(U p,U a){return (p&1?a:0)|(p&2?a<<4:0);}
int rnk(const array<U,4>& X){
 E P;for(U q=1;q<4;q++)for(U a=X[q];a;a&=a-1)P.ins(proj(q,__builtin_ctz(a)));return P.r;
}
void solve(const AT&X,St&S){
 ++S.charts;array<U,4>mask{};array<Menu,4>M;
 for(int q=1;q<=3;q++)for(U I=1;I<16;I++)if(__builtin_popcount(I)>1){
  const auto V=ou(X[q],I);
  bool ok=true;for(int j=0;j<4;j++)if(!(I>>j&1)&&V[j]&&V[j]!=v[j])ok=false;
  if(ok){mask[q]|=1u<<I;M[q].push_back({I,V});}
 }
 const int n=rnk(mask);++S.pre[n];if(n!=8)return;++S.base;
 array<array<U,32>,4>C{};
 for(int q=1;q<=3;q++)for(U h=0;h<32;h++)C[q][h]=good(M[q],h);
 for(U a=0;a<32;a++)for(U b=0;b<32;b++){
  // β coordinate representatives may not XOR in canonical order if the chosen
  // cross-section is not a vector subspace; verify actual quotient addition.
  const U ab=a^b;
  const array<U,4>Y{0,C[1][a],C[2][b],C[3][ab]};
  const int m=rnk(Y);++S.real[m];
  if(m==8){++S.after; if(S.after<=25)cout<<"WITNESS alpha "<<X[1][0]<<','<<X[2][0]<<' '<<X[1][1]<<','<<X[2][1]<<' '<<X[1][2]<<','<<X[2][2]<<' '<<X[1][3]<<','<<X[2][3]<<" beta "<<a<<' '<<b<<" masks "<<Y[1]<<' '<<Y[2]<<' '<<Y[3]<<endl;}
 }
}
int main(){
 setup();
 for(U a=0;a<32;a++)for(U b=0;b<32;b++)for(int i=0;i<4;i++)assert(B[a][i]^B[b][i]^B[a^b][i] ? (B[a][i]^B[b][i]^B[a^b][i])==v[i] : true);
 St S;
 for(U norm:{2u,6u,14u}){
  E P;array<U,2>A0{};int n=0;
  for(U a=2;a<16;a+=2)if(!__builtin_parity(a&norm)){A0[n++]=a;if(n==2)break;}
  assert(n==2);
  for(auto a1:A[1])for(auto a2:A[2])for(auto a3:A[3]){
   AT X{};for(int s=0;s<2;s++)X[s+1]={A0[s],a1[s],a2[s],a3[s]};for(int i=0;i<4;i++)X[3][i]=X[1][i]^X[2][i];
   solve(X,S);
  }
  cout<<"progress "<<norm<<" alpha "<<S.charts<<" pre "<<S.base<<" rank8 "<<S.after<<endl;
 }
 cout<<"SUMMARY alpha "<<S.charts<<" pre "<<S.base<<" rank8 "<<S.after;
 for(int i=0;i<=8;i++)cout<<" ranks "<<i<<' '<<S.pre[i]<<' '<<S.real[i];cout<<endl;
}
