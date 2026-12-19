#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <chrono>
using U=uint32_t;using V=uint64_t;
struct L{
 std::array<V,6>B{};
 void flip(U j){B[j>>6]^=1ull<<(j&63);}
 int hi()const{for(int j=5;j>=0;j--)if(B[j])return 64*j+63-__builtin_clzll(B[j]);return -1;}
 bool at(U j)const{return (B[j>>6]>>(j&63))&1;}
 L&operator^=(L const&y){for(U j=0;j<6;j++)B[j]^=y.B[j];return *this;}
};
struct E{
 std::array<L,384> R{};U r=0;
 void add(L x){for(int j=x.hi();j>=0;j=x.hi())if(R[j].at(j))x^=R[j];else{R[j]=x;r++;return;}}
 L rem(L x)const{for(int i=x.hi();i>=0;i--)if(x.at(i)&&R[i].at(i))x^=R[i];return x;}
};
struct B{
 std::array<U,18>R{};U r=0;
 void add(U u){while(u){U j=31-__builtin_clz(u);if(R[j])u^=R[j];else{R[j]=u;r++;return;}}}
 std::vector<U> ker()const{
  std::vector<U>V;
  for(U j=0;j<18;j++)if(!R[j]){
   U v=1u<<j;for(U h=j+1;h<18;h++)if(R[h]&&(__builtin_popcount(R[h]&v)&1))v^=1u<<h;
   V.push_back(v);
  }
  return V;
 }
};
struct Perm{std::array<U,4>f{},iv{};};
std::vector<Perm> perms(){std::array<U,4>P{0,1,2,3};std::vector<Perm>R;do{Perm Q;Q.f=P;for(U i=0;i<4;i++)Q.iv[P[i]]=i;R.push_back(Q);}while(std::next_permutation(P.begin(),P.end()));return R;}
U mapV(U x,Perm const&P){
 std::array<U,4>S{x&63,(x>>6)&63,(x>>12)&63,0};
 U t=S[P.iv[3]];return (S[P.iv[0]]^t)|((S[P.iv[1]]^t)<<6)|((S[P.iv[2]]^t)<<12);
}
U mapU(U x,Perm const&P){
 U u=0;for(U i=0;i<4;i++)u|=((x>>(5*i))&31)<<(5*P.f[i]);return u;
}
L dyad(U a,U b){
 L s;for(U x=a;x;x&=x-1)for(U y=b;y;y&=y-1)s.flip(18*__builtin_ctz(x)+__builtin_ctz(y));return s;
}
int main(int argc,char**argv){
 auto t0=std::chrono::steady_clock::now();U secs=argc>1?atoi(argv[1]):55;
 auto done=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()>=secs;};
 std::array<U,4>P;for(U&p:P)std::cin>>p;
 std::vector<std::array<U,3>>T(32);for(auto&t:T)for(U&x:t)std::cin>>x;
 std::array<B,16> C;
 for(U q=1;q<16;q++){U n,v;std::cin>>n;while(n--){std::cin>>v;C[q].add(v);}}
 auto Vp=perms();
 std::array<std::vector<uint8_t>,24>Color;
 std::vector<std::vector<U>> PermV(24,std::vector<U>(1u<<18));
 std::array<std::vector<U>,16> V0;
 std::vector<std::vector<uint8_t>> Has(16,std::vector<uint8_t>(1u<<18));
 for(U q=1;q<16;q++){
  auto &S=V0[q];S.push_back(0);
  for(U z:C[q].R)if(z){
   U n=S.size();for(U k=0;k<n;k++)S.push_back(S[k]^z);
  }
  for(U z:S)Has[q][z]=1;
 }
 std::array<U,24>Inv{};
 for(U i=0;i<24;i++){
  for(U j=0;j<24;j++)if(Vp[i].iv==Vp[j].f)Inv[i]=j;
  for(U v=0;v<(1u<<18);v++)PermV[i][v]=mapV(v,Vp[i]);
  Color[i].resize(1u<<20);
  std::array<U,20>E{};for(U j=0;j<20;j++){U w=mapU(1u<<j,Vp[i]),v=0;for(U l=0;l<4;l++)v|=(__builtin_popcount(w&P[l])&1)<<l;E[j]=v;}
  for(U u=1;u<(1u<<20);u++)Color[i][u]=Color[i][u&(u-1)]^E[__builtin_ctz(u)];
 }
 std::array<V,19>hist{};E G;
 std::vector<std::pair<U,std::vector<U>>>D;
 for(U u=1;u<(1u<<20);u++){
  if(!(u&16383)&&done()){std::cout<<"CAP "<<u<<"\n";return 0;}
  U w=0,best=19;
  std::array<U,24> c{};for(U j=0;j<24;j++){c[j]=Color[j][u];if(c[j]&&C[c[j]].r<best){best=C[c[j]].r;w=j;}}
  if(!best){hist[0]++;continue;}
  B R;
  if(best==19){for(U j=0;j<18;j++)R.add(1u<<j);}
  else for(U x:V0[c[w]])if(x){
   U v=PermV[Inv[w]][x];bool good=true;
   for(U j=0;j<24;j++)if(c[j]&&!Has[c[j]][PermV[j][v]]){good=false;break;}
   if(good)R.add(v);
  }
  hist[R.r]++;
  if(R.r){
   std::vector<U>S;for(U v:R.R)if(v){G.add(dyad(u,v));S.push_back(v);}
   D.push_back({u,S});
  }
 }
 std::cout<<"HIST";for(V v:hist)std::cout<<" "<<v;std::cout<<"\n";
 std::array<L,24>Par{};for(auto t:T)for(U x=t[2];x;x&=x-1)Par[__builtin_ctz(x)]^=dyad(t[0],t[1]);
 U miss=0;for(L v:Par)miss+=(G.rem(v).hi()>=0);
 std::cout<<"TARGET "<<G.r<<" "<<miss<<" "<<D.size()<<"\n";
 if(D.size()<=50000)for(auto [u,V]:D){std::cout<<"SPECIAL "<<u;for(U y:V)std::cout<<" "<<y;std::cout<<"\n";}
}
