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
struct Trial {
 const All&A;bool dump;
 Code B;
 std::array<X,256>by_z{};
 std::array<U,512>epoch{};
 std::array<std::array<Q,8>,512>Eq{};
 std::array<bool,512>H{};
 U tag=0;
 Q chart=0,atoms=0,ob=0;
 bool put(U x,U y,U z,U e,bool h){
  std::array<Q,8> t{};
  for(U w=x;w;w&=w-1)for(U v=y;v;v&=v-1){
   U j=(B.d*std::countr_zero(w)+std::countr_zero(v))*e;
   U w0=j>>6,i=j&63;
   t[w0]|=Q(z)<<i;
   if(i+e>64)t[w0+1]|=Q(z)>>(64-i);
  }
  for(int j=(8*B.d*e-1)/64;j>=0;j--)while(t[j]){
   U k=64*j+63-std::countl_zero(t[j]);
   if(epoch[k]!=tag){epoch[k]=tag;Eq[k]=t;H[k]=h;return false;}
   for(int a=0;a<=j;a++)t[a]^=Eq[k][a];
   h^=H[k];
  }
  return h;
 }
 void side_test(const Code&C){
  if(++tag==0){epoch.fill(0);tag=1;}
  chart++;
  Q n0=atoms; bool bad=false;
  B.E.each([&](U y){
   X okx;
   for(U x=1;x<256;x++)if(C.K.has(x&y))okx.add(x);
   C.E.each([&](U z){
    if(y&z)return; // A is independent.
    U q=(B.h[y]&z)^(C.h[z]&y);
    by_z[z].both(okx).each([&](U x){
     atoms++;
     bad|=put(x,B.z[y],C.z[z],C.d,std::popcount(x&q)&1);
    });
   });
  });
  if(bad){
   ob++;
   if(dump){
    std::cout<<"chart "<<B.d<<' '<<C.d<<' '<<atoms-n0;
    for(U j=0;j<B.d;j++)std::cout<<' '<<B.M[j];
    for(U j=0;j<C.d;j++)std::cout<<' '<<C.M[j];
    std::cout<<'\n';
   }
  }
 }
 void run(U d,std::array<U,8>V,U id){
  B.eval(d,V);
  for(U x=0;x<256;x++){
   bool check=true;for(U j=0;j<d;j++)check&=!(std::popcount(x&V[j])&1);
   if(check)B.K.add(x);
  }
  for(U z=1;z<256;z++)for(U x=1;x<256;x++)if(B.K.has(x&z))by_z[z].add(x);
  std::vector<U>G;
  for(U p=0;p<A.P.size();p++)if(A.apply(B.E,p)==B.E)G.push_back(p);
  assert(!G.empty());std::vector<char>vis(A.C.size());
  for(U i=0;i<A.C.size();i++){
   if(vis[i])continue;
   auto [K,R]=A.C[i];Code Cc;
   U r=0;while(r<8&&R[r])r++;
   Cc.dual(r,R,K);
   for(U p:G)vis[A.I.at(A.apply(K,p))]=1;
   side_test(Cc);
  }
  assert(std::count(vis.begin(),vis.end(),char(1))==A.C.size());
  std::cout<<"done "<<id<<" stabilizer="<<G.size()<<" charts="<<chart<<" atoms="<<atoms<<" ob="<<ob<<'\n';
 }
};
int main(int argc,char **argv){
 U cmin=argc>1?std::stoul(argv[1]):3;assert(cmin>=3&&cmin<=8);
 All A(cmin);
 const std::array<std::array<U,8>,8>C{{{30,102,173}, {7,25,97,170}, {30,45,75,136},
   {7,25,42,75,139}, {30,45,75,128}, {30,45,75,135}, {30,42,76,135}, {7,25,42,75,128}}};
 for(U i=0;i<C.size();i++){
  U d=0;while(d<8&&C[i][d])d++;
  Trial T{A,argc>2};T.run(d,C[i],i);
 }
}
