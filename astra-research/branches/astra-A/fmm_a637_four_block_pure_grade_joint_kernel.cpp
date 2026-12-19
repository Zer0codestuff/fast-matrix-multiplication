#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <chrono>
using U=uint32_t;using Z=uint64_t;
struct A{
 std::array<Z,5>B{};
 void flip(U j){B[j>>6]^=1ull<<(j&63);}
 int hi()const{for(int j=4;j>=0;j--)if(B[j])return 64*j+63-__builtin_clzll(B[j]);return -1;}
 bool at(U j)const{return (B[j>>6]>>(j&63))&1;}
 A&operator^=(A const&y){for(U j=0;j<5;j++)B[j]^=y.B[j];return *this;}
};
struct E{
 std::array<A,320> R{};U r=0;
 void add(A x){for(int j=x.hi();j>=0;j=x.hi())if(R[j].at(j))x^=R[j];else{R[j]=x;r++;return;}}
 A rem(A x)const{for(int i=x.hi();i>=0;i--)if(x.at(i)&&R[i].at(i))x^=R[i];return x;}
};
unsigned pc(U u){return __builtin_popcount(u);}
struct Triple{U a,b,c;};
struct Perm{std::array<U,4>f{},iv{};};
std::vector<Perm> perms(){std::array<U,4>P{0,1,2,3};std::vector<Perm>R;do{Perm Q;Q.f=P;for(U i=0;i<4;i++)Q.iv[P[i]]=i;R.push_back(Q);}while(std::next_permutation(P.begin(),P.end()));return R;}
U color(U b,std::array<U,5>const&P){U q=0;for(U i=0;i<5;i++)q|=(pc(b&P[i])&1)<<i;return q;}
U mapb(U b,Perm const&P){
 U w=0;for(U i=0;i<4;i++)w|=((b>>(4*i))&15)<<(4*P.f[i]);return w;
}
U mapc(U x,Perm const&P){
 std::array<U,4>S{x&63,(x>>6)&63,(x>>12)&63,0};
 U t=S[P.iv[3]];return (S[P.iv[0]]^t)|((S[P.iv[1]]^t)<<6)|((S[P.iv[2]]^t)<<12);
}
A pair(U b,U x){
 A z;for(U v=b;v;v&=v-1)for(U w=x;w;w&=w-1)z.flip(18*__builtin_ctz(v)+__builtin_ctz(w));return z;
}
int main(int argc,char**argv){
 U ns;std::cin>>ns;auto PP=perms();std::vector<U> I,J;
 std::array<int,32> IJ;IJ.fill(-1);for(U q=0;q<32;q++){if(pc(q)==2)I.push_back(q);if(pc(q)==3){IJ[q]=J.size();J.push_back(q);}}
 std::vector<std::vector<U>> CP(PP.size(),std::vector<U>(1u<<18));
 for(U i=0;i<PP.size();i++)for(U x=0;x<CP[i].size();x++)CP[i][x]=mapc(x,PP[i]);
 std::vector<U> IP(PP.size(),-1u);for(U i=0;i<PP.size();i++)for(U j=0;j<PP.size();j++)if(PP[i].iv==PP[j].f)IP[i]=j;
 for(U k=0;k<ns;k++){
  U cs,n;std::array<U,5>P;std::cin>>cs>>n;for(U&v:P)std::cin>>v;std::vector<Triple>T(n);for(auto&t:T)std::cin>>t.a>>t.b>>t.c;
  std::array<A,200>F{};
  for(auto t:T){U b=color(t.b,P);
   for(U q=0;q<10;q++)for(U v=b&~I[q];v;v&=v-1){
    U r=IJ[I[q]|(v&-v)];assert(r<10);
    for(U u=t.a;u;u&=u-1)for(U w=t.c;w;w&=w-1)
     F[q*20+__builtin_ctz(u)].flip(r*18+__builtin_ctz(w));
   }
  }
  E G;for(auto x:F)G.add(x);assert(G.r==156);
  struct EB{
   std::array<U,18>B{};U r=0;
   void add(U u){while(u){U j=31-__builtin_clz(u);if(B[j])u^=B[j];else{B[j]=u;r++;return;}}}
   std::vector<U> ker()const{
    std::vector<U> N;
    for(U i=0;i<18;i++)if(!B[i]){
     U v=1u<<i;for(U j=i+1;j<18;j++)if(B[j]&&(pc(v&B[j])&1))v^=1u<<j;
     N.push_back(v);
    }
    return N;
   }
  };
  std::array<EB,32>D{};
  for(U b=1;b<32;b++)for(U q=0;q<10;q++){
   std::array<A,18>L{};
   for(U x=0;x<18;x++){
    A z;for(U u=b&~I[q];u;u&=u-1)z.flip(18*IJ[I[q]|(u&-u)]+x);
    L[x]=G.rem(z);
   }
   for(U j=0;j<180;j++){
    U z=0;for(U x=0;x<18;x++)if(L[x].at(j))z|=1u<<x;
    D[b].add(z);
   }
  }
  std::vector<std::array<EB,32>> All(PP.size());EB K;
  for(U s=0;s<PP.size();s++)for(U b=1;b<32;b++)for(U z:D[b].B)if(z){
   U u=0;for(U j=0;j<18;j++)if(pc(z&CP[s][1u<<j])&1)u|=1u<<j;
   All[s][b].add(u);K.add(u);
  }
  auto A0=K.ker();
  std::cout<<"UNIVERSAL "<<cs<<" "<<K.r;for(U z:A0)std::cout<<" "<<z;std::cout<<"\n";
  std::array<Z,19> H{};E Pair;
  for(U b=1;b<(1u<<16);b++){
   EB G;for(U s=0;s<PP.size();s++){
    U q=color(mapb(b,PP[s]),P);for(U z:All[s][q].B)if(z)G.add(z);
    if(G.r==K.r)break;
   }
   H[18-G.r]++;
   if(G.r==K.r)continue;
   auto L=G.ker();
   std::cout<<"SPECIAL "<<cs<<" "<<b;
   for(U z:L)std::cout<<" "<<z;std::cout<<"\n";
   for(U z:L)Pair.add(pair(b,z));
  }
  for(U i=0;i<16;i++)for(U z:A0)Pair.add(pair(1u<<i,z));
  std::cout<<"END "<<cs<<" "<<Pair.r;for(Z n:H)std::cout<<" "<<n;std::cout<<"\n";

 }
}
