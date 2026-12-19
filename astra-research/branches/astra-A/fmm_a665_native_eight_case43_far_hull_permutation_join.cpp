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
 auto Vp=perms();std::array<std::array<std::vector<U>,16>,24> Eq;
 std::array<std::vector<uint8_t>,24>Color;
 B Common;for(U i=0;i<24;i++){
  for(U q=1;q<16;q++)for(U u:C[q].ker()){
   U z=0;for(U j=0;j<18;j++)z|=(__builtin_popcount(u&mapV(1u<<j,Vp[i]))&1)<<j;
   Eq[i][q].push_back(z);Common.add(z);
  }
  Color[i].resize(1u<<20);
  std::array<U,20>E{};for(U j=0;j<20;j++){U w=mapU(1u<<j,Vp[i]),v=0;for(U l=0;l<4;l++)v|=(__builtin_popcount(w&P[l])&1)<<l;E[j]=v;}
  for(U u=1;u<(1u<<20);u++)Color[i][u]=Color[i][u&(u-1)]^E[__builtin_ctz(u)];
 }
 std::cout<<"UNIVERSAL "<<Common.r;for(U v:Common.ker())std::cout<<" "<<v;std::cout<<"\n"<<std::flush;
 std::array<V,19>hist{};E G;
 for(U j=0;j<20;j++)for(U v:Common.ker())G.add(dyad(1u<<j,v));
 std::vector<std::pair<U,std::vector<U>>>D;
 for(U u=1;u<(1u<<20);u++){
  if(!(u&16383)&&done()){std::cout<<"CAP "<<u<<"\n";return 0;}
  B R;
  for(U j=0;j<24;j++){
   for(U q:Eq[j][Color[j][u]])R.add(q);
   if(R.r==Common.r)break;
  }
  hist[18-R.r]++;
  if(R.r==Common.r)continue;
  auto V=R.ker();for(U v:V)G.add(dyad(u,v));
  D.push_back({u,V});
 }
 std::cout<<"HIST";for(V v:hist)std::cout<<" "<<v;std::cout<<"\n";
 std::array<L,24>Par{};for(auto t:T)for(U x=t[2];x;x&=x-1)Par[__builtin_ctz(x)]^=dyad(t[0],t[1]);
 U miss=0;for(L v:Par)miss+=(G.rem(v).hi()>=0);
 std::cout<<"TARGET "<<G.r<<" "<<miss<<" "<<D.size()<<"\n";
 if(D.size()<=50000)for(auto [u,V]:D){std::cout<<"SPECIAL "<<u;for(U y:V)std::cout<<" "<<y;std::cout<<"\n";}
}
