#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=unsigned;
using Q=uint64_t;
struct X{
 std::array<Q,4> v{};
 void add(U u){v[u>>6]|=Q(1)<<(u&63);}
 bool has(U u)const{return v[u>>6]>>(u&63)&1;}
 X both(X x)const{for(U j=0;j<4;j++)x.v[j]&=v[j];return x;}
 template<typename F> void each(F f)const{
  for(U i=0;i<4;i++)for(Q z=v[i];z;z&=z-1)f(64*i+std::countr_zero(z));
 }
 bool operator==(const X&o)const{return v==o.v;}
};
struct Hash{std::size_t operator()(const X&x)const{
 Q t=0;for(U i=0;i<4;i++){Q z=x.v[i];z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;t^=std::rotl(z^(z>>31),13*i);}return t;
}};
struct Code{
 U d;std::array<U,8>M{};
 X K{}, E{};
 std::array<unsigned char,256> z{},h{};
 Code(){d=0;}
 void eval(U n,const std::array<U,8>&B){
  d=n;M=B;
  std::array<U,256> e{},g{};
  for(U k=1;k<(1u<<n);k++){
   U w=k&(k-1),t=B[std::countr_zero(k)];
   e[k]=e[w]^t;g[k]=g[w]^(e[w]&t);
   E.add(e[k]);z[e[k]]=k;h[e[k]]=g[k];
  }
 }
 void dual(U r,const std::array<U,8>&B,X R){
  K=R;U p=0;for(U i=0;i<r;i++)p|=1u<<std::countr_zero(B[i]);
  std::array<U,8>M{};
  U n=0;for(U i=0;i<8;i++)if(!(p>>i&1)){
   U x=1u<<i;for(U j=0;j<r;j++)if(B[j]>>i&1)x|=1u<<std::countr_zero(B[j]);
   for(U j=0;j<r;j++)assert(!(std::popcount(x&B[j])&1));
   M[n++]=x;
  }
  assert(n==8-r);eval(n,M);
 }
};
struct All{
 std::vector<std::array<unsigned char,256>> P;
 std::vector<std::pair<X,std::array<U,8>>> C;
 std::unordered_map<X,U,Hash>I;
 U cmin;
 All(U cmin):cmin(cmin){
  std::array<U,8>R{0,1,2,3,4,5,6,7};
  do{
   std::array<unsigned char,256>T{};
   for(U x=1;x<256;x++)T[x]=T[x&(x-1)]^(1u<<R[std::countr_zero(x)]);
   P.push_back(T);
  }while(std::next_permutation(R.begin(),R.end()));
  assert(P.size()==40320);
  std::array<U,8>B{};
  for(U p=0;p<256;p++){
   U r=std::popcount(p);
   if(8-r<cmin)continue;
   auto f=[&](auto &self,U w,U j)->void{
    if(!w){
     X K;K.add(0);
     for(U i=0;i<r;i++){X Q=K;Q.each([&](U x){K.add(x^B[i]);});}
     for(U i=0;i<8;i++)if(K.has(1u<<i))return;
     bool ok=I.emplace(K,C.size()).second;assert(ok);
     std::array<U,8>D{}; for(U j=0;j<r;j++)D[j]=B[j];
     C.push_back({K,D});return;
    }
    U t=w&-w,m=(255^p)&~(2*t-1);
    for(U x=m;;x=(x-1)&m){B[j]=t|x;self(self,w^t,j+1);if(!x)break;}
   };
   f(f,p,0);
  }
  std::cerr<<"C relation spaces "<<C.size()<<"\n";
 }
 X apply(X K,U p)const{
  X L;K.each([&](U x){L.add(P[p][x]);});return L;
 }
};
struct Trial{
 const All&A;
 Code B;
 std::vector<U>G;
 std::array<U,256>epoch{};
 std::array<std::array<Q,4>,256>Eq{};
 std::array<bool,256>H{};
 U tag=0;Q charts=0,atoms=0,ob=0;
 bool put(U x,U y,U z,bool h){
  std::array<Q,4> t{};
  for(U w=x;w;w&=w-1)for(U v=y;v;v&=v-1){
   U j=(B.d*std::countr_zero(w)+std::countr_zero(v))*7;
   U w0=j>>6,i=j&63;
   t[w0]|=Q(z)<<i;
   if(i+7>64)t[w0+1]|=Q(z)>>(64-i);
  }
  for(int j=(7*B.d*7-1)/64;j>=0;j--)while(t[j]){
   U k=64*j+63-std::countl_zero(t[j]);
   if(epoch[k]!=tag){epoch[k]=tag;Eq[k]=t;H[k]=h;return false;}
   for(int a=0;a<=j;a++)t[a]^=Eq[k][a];
   h^=H[k];
  }
  return h;
 }
 void test(U p,U q){
  Code C,D;X P,Q0;P.add(0);P.add(p);Q0.add(0);Q0.add(q);
  std::array<U,8> V{},W{};V[0]=p;W[0]=q;
  C.dual(1,V,P);D.dual(1,W,Q0);
  assert(C.d==7&&D.d==7);
  if(++tag==0){tag=1;epoch.fill(0);}
  charts++;Q n0=atoms; bool bad=false;
  B.E.each([&](U y){
   X okx;
   C.E.each([&](U x){U t=x&y;if(!t||t==q)okx.add(x);});
   D.E.each([&](U z){
    U yz=y&z;
    if(yz&&yz!=p)return;
    U qr=(B.h[y]&z)^(D.h[z]&y);
    okx.each([&](U x){
     if(!B.K.has(x&z))return;
     atoms++;U t=std::popcount(x&yz);assert(!(t&1));
     bad|=put(C.z[x],B.z[y],D.z[z],((t>>1)^std::popcount((x&qr)^(C.h[x]&yz)))&1);
    });
   });
  });
  if(bad){
   ob++;std::cout<<"chart "<<B.d<<' '<<p<<' '<<q<<' '<<atoms-n0;
   for(U j=0;j<B.d;j++)std::cout<<' '<<B.M[j];std::cout<<std::endl;
  }
 }
 void run(U d,std::array<U,8>V,U id){
  B.eval(d,V);
  for(U x=0;x<256;x++){
   bool check=true;for(U j=0;j<d;j++)check&=!(std::popcount(x&V[j])&1);
   if(check)B.K.add(x);
  }
  for(U i=0;i<A.P.size();i++)if(A.apply(B.E,i)==B.E)G.push_back(i);
  std::array<bool,256> BB{};
  for(U p=1;p<256;p++){
   if(BB[p]||std::popcount(p)<2)continue;
   std::vector<U>H;
   for(U i:G){BB[A.P[i][p]]=true;if(A.P[i][p]==p)H.push_back(i);}
   std::array<bool,256> CC{};
   for(U q=1;q<256;q++){
    if(CC[q]||std::popcount(q)<2)continue;
    for(U i:H)CC[A.P[i][q]]=true;
    test(p,q);
   }
  }
  std::cout<<"done "<<id<<" stabilizer="<<G.size()<<" charts="<<charts<<" atoms="<<atoms<<" ob="<<ob<<std::endl;
 }
};
int main(){
 All A(8);
 const std::array<std::array<U,8>,8>C{{{30,102,173}, {7,25,97,170}, {30,45,75,136},
   {7,25,42,75,139}, {30,45,75,128}, {30,45,75,135}, {30,42,76,135}, {7,25,42,75,128}}};
 for(U i=0;i<C.size();i++){
  U d=0;while(d<8&&C[i][d])d++;
  Trial T{A};T.run(d,C[i],i);
 }
}
