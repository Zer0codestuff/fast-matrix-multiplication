#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,20>P{},Q{};int r=0;
 void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}
 pair<U,U>solve(U a)const{U r=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,r};a^=P[j],r^=Q[j];}return {0,r};}
};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using T=array<U,5>;
T renorm(const T&x,const T&Order,U n){
 E F;T A{};for(U i=0;i<n;i++){
  auto[z,c]=F.solve(x[Order[i]]);if(z){U d=1u<<F.r;F.ins(z,c^d);c=d;}A[i]=c;
 }
 return A;
}
bool canon(const T&A,U n){
 T p{0,1,2,3,4};
 do{if(renorm(A,p,n)<A)return false;}while(next_permutation(p.begin(),p.begin()+n));
 return true;
}
vector<T> letters(U n,U k,bool can){
 vector<T>R;T A{};
 auto rec=[&](auto&&f,U i,U d)->void{
  if(i==n){if(d==k&&(!can||canon(A,n)))R.push_back(A);return;}
  if(d+n-i<k)return;
  for(U a=1;a<=(1u<<d);a++)if(a<(1u<<d)||d<k){A[i]=a;f(f,i+1,d+(a==(1u<<d)));}
 };
 rec(rec,0,0);return R;
}
int main(int argc,char**argv){
 U n=stoi(argv[1]),a=stoi(argv[2]),b=stoi(argv[3]);
 auto A=letters(n,a,true),B=letters(n,b,false);
 uint64_t full=0,sign=0,yes=0;array<array<uint64_t,5>,5>H{};
 for(auto p:A)for(auto q:B){
  E P;array<U,32>V{};vector<array<U,3>>atom;
  for(U i=0;i<n;i++)P.ins(dy(p[i],q[i]));if(P.r!=int(n))continue;++full;
  for(U x=1;x<(1u<<n);x++){
   U j=__builtin_ctz(x),d=V[x&(x-1)]^dy(p[j],q[j]);V[x]=d;
   bool good=true;U a=0,b=0;
   for(U i=0;i<4;i++)if(U y=d>>(5*i)&31){a|=1u<<i;if(!b)b=y;else if(b!=y)good=false;}
   if(a&&b&&good)atom.push_back({a,b,x});
  }
  for(U f=1;f<(1u<<n);f++){
   E Z,X,Y;U a0=0,b0=0,n1=0;
   for(auto [a,b,x]:atom)if(!__builtin_parity(f&x))Z.ins(V[x]);else{
    if(!a0)a0=a,b0=b; X.ins(a^a0);Y.ins(b^b0);++n1;
   }
   if(Z.r!=int(n-1))continue;++sign;++H[X.r][Y.r];
   if(X.r<3||Y.r<3)continue;
   ++yes;
   if(yes<50){
    cout<<"PASS A";for(auto x:p)cout<<' '<<x;cout<<" B";for(auto x:q)cout<<' '<<x;
    cout<<" f "<<f<<" raw "<<n1<<" affine "<<X.r<<' '<<Y.r<<" C";
    for(auto[a,b,x]:atom)if(__builtin_parity(f&x))cout<<' '<<a<<','<<b;cout<<endl;
   }
  }
 }
 cout<<"SUMMARY "<<n<<' '<<a<<' '<<b<<" A "<<A.size()<<" B "<<B.size()<<" full "<<full<<" signs "<<sign<<" pass "<<yes<<endl;
 for(U i=0;i<5;i++)for(U j=0;j<5;j++)if(H[i][j])cout<<"HIST "<<i<<' '<<j<<' '<<H[i][j]<<endl;
}
