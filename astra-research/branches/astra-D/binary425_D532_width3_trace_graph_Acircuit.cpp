#define main d529_main
#include "binary425_D529_width3_trace_graph.cpp"
#undef main
#include <map>
#include <set>
using W=uint64_t;
struct E20{array<U,20>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}U rem(U a)const{for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j];return a;}};
U dy(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(5*j);return z;}
U pi(U t){U z=0;for(int i=0;i<4;i++){z|=((t>>(5*i+3))&1)<<i;z|=((t>>(5*i+4))&1)<<(4+i);}return z;}
U lift(const array<U,8>&X,U y){U z=0;for(;y;y&=y-1)z^=X[__builtin_ctz(y)];return z;}
const U au[4]={1,2,4,7};
struct St2{uint64_t H=0,Htest=0,B=0,Btest=0,pairs=0,tails=0,full=0;array<uint64_t,10>hist{};};
void test(const AT&H,const array<Vec,4>&V,const E20&T,St2&S,int aa,int bb){
 ++S.Btest;array<U,8>X{};array<U,4>BM{};
 for(U i=0;i<3;i++)for(U s=0;s<2;s++){
  U q=1u<<s;U g=dy(au[i],(q<<3)^V[q][i])^dy(H[q][i],v[i]);assert(pi(g)==proj(q,au[i]));X[i+4*s]=g;
 }
 for(U q=1;q<=3;q++)for(U a=1;a<8;a++){
  U x=lift(X,proj(q,a))^dy(a,q<<3);
  assert(!pi(x));for(U c=0;c<8;c++)if(!T.rem(x^dy(a,c))){BM[q]|=1u<<a;break;}
 }
 array<map<U,U>,4>N;
 for(U q=1;q<=3;q++)for(U a=8;a<16;a++){
  U x=lift(X,proj(q,a^8))^dy(a^8,q<<3);assert(!pi(x));
  for(U c=0;c<8;c++)N[q][T.rem(x^dy(a,c))]|=1u<<a;
 }
 set<array<U,4>>seen;
 for(U p=1;p<=3;p++)for(U q=p+1;q<=3;q++)for(auto [x,ax]:N[p])for(auto [y,ay]:N[q]){
  ++S.pairs;array<U,4>Z{};Z[p]=x;Z[q]=y;Z[p^q]=x^y;if(!seen.insert(Z).second)continue;++S.tails;
  auto Y=BM;Y[p]|=ax;Y[q]|=ay;auto I=N[p^q].find(Z[p^q]);if(I!=N[p^q].end())Y[p^q]|=I->second;
  const int n=rnk(Y);++S.hist[n];if(n!=8)continue;++S.full;
  if(S.full<=25000){
   cout<<"CIRCUIT alpha";for(U i=0;i<4;i++)cout<<' '<<H[1][i]<<','<<H[2][i];cout<<" beta "<<aa<<' '<<bb<<" tails "<<Z[1]<<' '<<Z[2]<<" masks "<<Y[1]<<' '<<Y[2]<<' '<<Y[3]<<'\n';
  }
 }
}
int main(){
 setup();St2 S;E20 T;for(U i=0;i<4;i++)T.ins(dy(au[i],v[i]));assert(T.r==4);
 array<vector<array<U,2>>,4>A;
 for(U i=0;i<4;i++)for(U a=1;a<8;a++)if(a<(a^au[i]))for(U b=0;b<8;b++)if(b<(b^au[i])){
  if(i==0&&b!=0)continue; // eta -> eta+t sets alpha_0(q1)=eta
  if(i==1&&b>=min(b^au[0],b^au[0]^au[1]))continue; // remaining t=u0
  A[i].push_back({a,b^8});
 }
 for(auto a0:A[0])for(auto a1:A[1])for(auto a2:A[2])for(auto a3:A[3]){
  ++S.H;AT H{};H[1]={a0[0],a1[0],a2[0],a3[0]};H[2]={a0[1],a1[1],a2[1],a3[1]};
  for(U i=0;i<4;i++)H[3][i]=H[1][i]^H[2][i];
  E20 G=T;for(U i=0;i<4;i++)for(U q=1;q<=2;q++)G.ins(dy(H[q][i],v[i]));if(G.r<12)continue;++S.Htest;
  array<vector<U>,4>C;
  for(U q=1;q<=2;q++){
   U t=0;for(U i=0;i<4;i++)t^=dy(H[q][i],v[i]);
   for(U b=0;b<32;b++){
    ++S.B;U z=t;for(U i=0;i<4;i++)z^=dy(au[i],B[b][i]);
    if(!T.rem(z))C[q].push_back(b);
   }
  }
  for(U a:C[1])for(U b:C[2]){
   array<Vec,4>V{};V[1]=B[a];V[2]=B[b];V[3]=B[a^b];test(H,V,T,S,a,b);
  }
 }
 cout<<"SUMMARY alpha "<<S.H<<" full-diag "<<S.Htest<<" Btested "<<S.B<<" compatible "<<S.Btest<<" pairs "<<S.pairs<<" tails "<<S.tails<<" rank8 "<<S.full;
 for(U n=0;n<=8;n++)cout<<" ranks "<<n<<' '<<S.hist[n];cout<<endl;
}
