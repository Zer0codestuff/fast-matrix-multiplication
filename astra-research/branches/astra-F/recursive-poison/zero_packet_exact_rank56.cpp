#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using U=unsigned;
using W=uint64_t;
using X=__uint128_t;
unsigned ctz(X x){assert(x);return W(x)?__builtin_ctzll(W(x)):64+__builtin_ctzll(W(x>>64));}
unsigned high(X x){assert(x);return W(x>>64)?127-__builtin_clzll(W(x>>64)):63-__builtin_clzll(W(x));}
U N,Q;
struct Space{
 W W0=0,E=0;
 U d=0;
 std::array<unsigned char,64> basis{},coords{};
 std::array<std::array<unsigned char,6>,64> integer{};
 std::array<W,64> compat{};
 std::vector<U> act;
};
W span(const std::vector<U>&B){
 std::vector<U>L{0};
 for(U a:B){
  assert(std::find(L.begin(),L.end(),a)==L.end());
  for(U i=0,k=L.size();i<k;i++)L.push_back(L[i]^a);
 }
 W M=0;for(U u:L)M|=W(1)<<u;return M;
}
Space data(W W0){
 Space S;S.W0=W0;
 std::vector<U> B;
 W E0=1;
 for(U x=1;x<Q;x++){
  bool ok=true;
  for(W z=W0;z;z&=z-1)if(__builtin_parity(x&__builtin_ctzll(z))){ok=false;break;}
  if(!ok)continue;
  S.E|=W(1)<<x;
  if(!(E0>>x&1)){
   B.push_back(x);E0=span(B);
  }
 }
 assert((E0|1)==(S.E|1));
 S.d=B.size();assert(S.d>=3&&S.d<N);
 for(U i=1;i<(1u<<S.d);i++){
  U x=0;
  for(U u=i;u;u&=u-1)x^=B[__builtin_ctz(u)];
  S.coords[x]=i;
  for(U u=i;u;u&=u-1){
   U b=B[__builtin_ctz(u)];
   for(U j=0;j<N;j++)S.integer[x][j]+=b>>j&1;
  }
 }
 for(U x=0;x<Q;x++)for(U y=0;y<Q;y++)if(W0>>(x&y)&1)S.compat[x]|=W(1)<<y;
 return S;
}
X product(U a,U b,U c,U m,U n){
 X R=0;for(U i=a;i;i&=i-1)for(U j=b;j;j&=j-1)R|=X(c)<<(n*(m*__builtin_ctz(i)+__builtin_ctz(j)));return R;
}
struct Lin{
 std::array<X,128>F{};
 std::array<bool,128>h{};
 bool add(X a,bool s){
  while(a){
   U p=high(a);
   if(!F[p]){F[p]=a;h[p]=s;return false;}
   a^=F[p];s^=h[p];
  }
  return s;
 }
};
int main(int argc,char**argv){
 assert(argc>=2);
 N=std::stoul(argv[1]);assert(N==4||N==5||N==6);Q=1u<<N;
 bool all=argc>2&&std::stoul(argv[2]);
 std::set<W>I;
 W units=0;for(U j=0;j<N;j++)units|=W(1)<<(1u<<j);
 std::vector<U>B;
 auto enumer=[&](auto &self,U x,W w)->void{
  if(!B.empty()&&!(w&units))I.insert(w);
  if(B.size()==N-3)return;
  for(U y=x+1;y<Q;y++)if(!(w>>y&1)){
   B.push_back(y);W t=w;
   for(W z=w;z;z&=z-1)t|=W(1)<<(__builtin_ctzll(z)^y);
   if(!(t&units))self(self,y,t);
   B.pop_back();
  }
 };
 enumer(enumer,0,1);
 std::unordered_map<W,U>ix;std::vector<Space>S;
 for(W w:I){ix[w]=S.size();S.push_back(data(w));}
 std::array<U,6>P{};for(U j=0;j<N;j++)P[j]=j;
 std::vector<std::array<U,64>>perm;
 do{
  std::array<U,64>T{};
  for(U v=1;v<Q;v++)T[v]=T[v&(v-1)]^(1u<<P[__builtin_ctz(v)]);
  perm.push_back(T);
 }while(std::next_permutation(P.begin(),P.begin()+N));
 std::vector<U>A0;
 for(U i=0;i<S.size();i++){
  auto &A=S[i];bool min=true;
  for(const auto &T:perm){
   W w=0;for(W v=A.W0;v;v&=v-1)w|=W(1)<<T[__builtin_ctzll(v)];
   U j=ix.at(w);A.act.push_back(j);min&=(j>=i);
  }
  if(min)A0.push_back(i);
 }
 std::cerr<<"rank "<<N<<" codes "<<S.size()<<" orbit reps "<<A0.size()<<'\n';
 W tested=0,legal=0;
 for(U a:A0){
  auto &A=S[a];std::vector<U>X0;
  for(U i=0;i<A.act.size();i++)if(A.act[i]==a)X0.push_back(i);
  std::vector<bool>seenb(S.size());W n0=tested;
  for(U b=0;b<S.size();b++){
   if(seenb[b])continue;
   auto &B=S[b];if(B.d<A.d)continue;
   std::vector<U>X1;
   for(U i:X0){seenb[B.act[i]]=true;if(B.act[i]==b)X1.push_back(i);}
   std::vector<bool>seenc(S.size());
   for(U c=0;c<S.size();c++){
    if(seenc[c])continue;
    auto &C=S[c];if(C.d<B.d)continue;
    for(U i:X1)seenc[C.act[i]]=true;
    Lin F;
    for(W x0=A.E;x0;x0&=x0-1){
     const U x=__builtin_ctzll(x0);
     for(W y0=B.E&C.compat[x];y0;y0&=y0-1){
      const U y=__builtin_ctzll(y0);const auto &U0=A.integer[x],&V0=B.integer[y];
      for(W z0=C.E&A.compat[y]&B.compat[x];z0;z0&=z0-1){
       const U z=__builtin_ctzll(z0);const auto& W0=C.integer[z];++legal;
       U h=0;for(U j=0;j<N;j++)h+=U0[j]*V0[j]*W0[j];
       assert(!(h&1));
       X v=product(A.coords[x],B.coords[y],C.coords[z],B.d,C.d);
       if(F.add(v,(h>>1)&1)){
        std::cout<<"HIT "<<N<<' '<<A.W0<<' '<<B.W0<<' '<<C.W0<<' '<<A.d<<' '<<B.d<<' '<<C.d<<" after "<<tested<<" charts "<<legal<<" legal"<<'\n';return 0;
       }
      }
     }
    }
    ++tested;
   }
  }
  std::cout<<a<<' '<<A.W0<<' '<<A.d<<' '<<tested-n0<<' '<<tested<<' '<<legal<<'\n';
 }
 std::cout<<"NO HIT rank "<<N<<" tested "<<tested<<" legal "<<legal<<'\n';
}
