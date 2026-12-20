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
using T=array<U,6>;
T renorm(const T&x,const T&Order,U n){
 E F;T A{};for(U i=0;i<n;i++){
  auto[z,c]=F.solve(x[Order[i]]);if(z){U d=1u<<F.r;F.ins(z,c^d);c=d;}A[i]=c;
 }
 return A;
}
bool canon(const T&A,U n){
 T p{0,1,2,3,4,5};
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
 const U n=6,a=stoi(argv[1]),b=stoi(argv[2]);
 auto A=letters(n,a,true),B=letters(n,b,false);
 uint64_t full=0,all=0,oneA=0,bothA=0,oneCorner=0,bothCorner=0,bothB=0,mixed=0;array<uint64_t,5>hist{};
 for(auto p:A)for(auto q:B){
  E P,F;for(U i=0;i<n;i++)P.ins(dy(p[i],q[i])),F.ins(dy(p[i],q[i]),1u<<i);
  if(P.r!=6)continue;++full;vector<array<U,3>>atom;
  for(U aa=1;aa<(1u<<a);aa++)for(U bb=1;bb<(1u<<b);bb++){
   auto[z,f]=F.solve(dy(aa,bb));if(!z)atom.push_back({aa,bb,f});
  }
  for(U f=1;f<(1u<<n);f++)for(U g=1;g<(1u<<n);g++)if(f!=g){
   E K;array<U,4>X{},Y{};
   for(auto[u,v,z]:atom){
    U r=__builtin_parity(f&z)|(__builtin_parity(g&z)<<1);
    if(!r)K.ins(z);else X[r]|=1u<<u,Y[r]|=1u<<v;
   }
   if(K.r!=4||!X[1]||!X[2])continue;++all;
   int A=0,Bv=0,C=0;
   for(U r:{1u,2u}){
    if(__builtin_popcount(X[r])>1)++A;
    if(__builtin_popcount(Y[r])>1)++Bv;
    bool ok=false;
    for(U u=X[r];u;u&=u-1)for(U v=Y[r];v;v&=v-1){
     auto [z,k]=P.solve(dy(__builtin_ctz(u),__builtin_ctz(v)));if(z)ok=true;
    }
    if(ok)++C;
   }
   if(Bv==2)++bothB;
   if((__builtin_popcount(X[1])>1&&__builtin_popcount(Y[2])>1)||(__builtin_popcount(X[2])>1&&__builtin_popcount(Y[1])>1))++mixed;
   if(A)++oneA;if(A==2)++bothA;if(C)++oneCorner;if(C==2)++bothCorner;
  }
 }
 cout<<"SUMMARY Awidth "<<a<<" Bwidth "<<b<<" full "<<full<<" labels "<<all<<" oneA "<<oneA<<" bothA "<<bothA<<" oneCorner "<<oneCorner<<" bothCorner "<<bothCorner<<" bothB "<<bothB<<" crossAB "<<mixed<<endl;
}
