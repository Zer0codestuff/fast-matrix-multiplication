#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,21>P{},Q{};int r=0;
 void ins(U a,U b=0){while(a){U j=31-__builtin_clz(a);assert(j<21);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}
 pair<U,U>solve(U a)const{U b=0;for(int j=20;j>=0;j--)if(a>>j&1)a^=P[j],b^=Q[j];return {a,b};}
 U rem(U x)const{while(x){U j=31-__builtin_clz(x); if(!P[j])return solve(x).first;x^=P[j];}return 0;}
};
U pm(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
array<U,21> rref(array<U,21>R){for(U j=0;j<20;j++)if(R[j])for(U i=j+1;i<20;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
struct H{U a,b,x,y,d;};
struct St{uint64_t charts=0,quotient=0,rank=0,cat=0,eval=0,unique=0,flags=0,raw10=0;};
void test(U u,const array<U,16>&B,const E&L,const vector<array<U,2>>&def,St&S){
 U v=B[u];assert(v);E C;
 for(U a=1;a<16;a++)if(B[a])for(U b=a+1;b<16;b++)if(B[b]&&B[a^b]==(B[a]^B[b])){
  C.ins(L.rem(pm(a,B[b])));
 }
 map<W,vector<H>>D;
 for(U a=1;a<16;a++)if(a!=u)for(U b=1;b<32;b++)if(b!=v){
  U X=pm(a,b),Y=pm(a^u,b^v),x=L.rem(X),y=L.rem(Y);if(!x||!y||x==y)continue;
  bool ok=true;for(auto [p,q]:def){
   U s=__builtin_parity(p&a)&__builtin_parity(q&b),t=__builtin_parity(p&(a^u))&__builtin_parity(q&(b^v));
   if(s==t){ok=false;break;}
  }
  if(!ok)continue;
  D[W(x)|(W(y)<<20)].push_back({a,b,X,Y,L.rem(pm(a,v))});
 }
 for(const auto &[g,V]:D){
  ++S.flags;E E0=C;for(auto h:V)E0.ins(h.d|(1u<<20));
  assert(E0.r<=10);if(E0.r<10)continue;++S.raw10;
  if(S.raw10<=25){
   cout<<"RAW10 root "<<u<<" key "<<g<<" old";for(U a=1;a<16;a++)if(B[a])cout<<' '<<a<<','<<B[a];cout<<" dirty";for(auto h:V)cout<<" ("<<h.a<<','<<h.b<<')';cout<<'\n';
  }
 }
}
int main(){
 string line;St S;set<pair<array<U,21>,U>>Seen;
 while(getline(cin,line))if(line.starts_with("FORM root ")){
  U u,d;string word;istringstream I(line.substr(10));I>>u>>word>>d>>word;assert(d==6&&word=="B");
  array<U,16>B{};E T;U n=0;
  for(int j=1;j<=11;j++){
   string z;I>>z;auto k=z.find(':');assert(k!=string::npos);U a=stoul(z.substr(0,k)),b=stoul(z.substr(k+1));B[a]=b;
   int t=T.r;T.ins(b,1u<<n);if(T.r>t)++n;
  }
  assert(n==6);for(U j=1;j<16;j++)if(B[j])B[j]=T.solve(B[j]).second;
  ++S.charts;
  for(U k=1;k<64;k++){
   ++S.quotient;U p=31-__builtin_clz(k);E L;array<U,16>C{};set<U>Z;bool ok=true;
   for(U a=1;a<16;a++)if(B[a]){
    U b=B[a];if(b>>p&1)b^=k;b=(b&((1u<<p)-1))|((b>>(p+1))<<p);
    if(!b||!Z.insert(b).second){ok=false;break;}
    C[a]=b;L.ins(pm(a,b));
   }
   if(!ok||L.r!=11)continue;++S.rank;
   for(U a=1;a<16&&ok;a++)for(U b=1;b<32;b++)if(C[a]!=b&&!L.rem(pm(a,b))){ok=false;break;}
   if(!ok)continue;++S.cat;
   vector<array<U,2>>D;U T0=0;
   for(U p=1;p<16;p++){
    E E0;for(U a=1;a<16;a++)if(C[a]&&__builtin_parity(a&p))E0.ins(C[a]);
    if(E0.r<4){ok=false;break;}
    if(E0.r==4){
     U phi=0;for(U q=1;q<32;q++){
      bool hit=false;for(U v:E0.P)if(__builtin_parity(v&q)){hit=true;break;}
      if(!hit){assert(!phi);phi=q;}
     }
     assert(phi);if(T0>>phi&1){ok=false;break;}T0|=1u<<phi;D.push_back({p,phi});
    }
   }
   if(!ok)continue;++S.eval;
   if(!Seen.insert({rref(L.P),u}).second)continue;++S.unique;
   test(u,C,L,D,S);
  }
  if(S.charts%32==0)cout<<"progress charts "<<S.charts<<" quotients "<<S.quotient<<" rank "<<S.rank<<" cat "<<S.cat<<" eval "<<S.eval<<" unique "<<S.unique<<" flags "<<S.flags<<" raw10 "<<S.raw10<<endl;
 }
 cout<<"SUMMARY charts "<<S.charts<<" quotients "<<S.quotient<<" rank "<<S.rank<<" cat "<<S.cat<<" eval "<<S.eval<<" unique "<<S.unique<<" flags "<<S.flags<<" raw10 "<<S.raw10<<endl;
}
