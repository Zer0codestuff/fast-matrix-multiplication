#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;using U=uint64_t;
struct E{array<U,33> p{};int r=0;void ins(U u){while(u){int j=63-__builtin_clzll(u);if(p[j])u^=p[j];else{p[j]=u;++r;return;}}}U rem(U u)const{for(int j=32;j>=0;j--)if(u>>j&1)u^=p[j];return u;}};
int main(int argc,char**argv){
 ifstream I(argv[1]);int m,n,c;I>>n>>m>>c;assert(n==20);array<U,20>X{};for(auto&x:X)I>>x;vector<U>Z(m);for(auto&x:Z){unsigned y;I>>x>>y;}
 E J;for(U u:X)J.ins(u);assert(J.r==20);
 ifstream L(argv[2]);string w;unsigned f,g,h;U keep;int r,missing,j=0;
 uint64_t H=0,passed=0;array<uint64_t,31>stat{};
 while(L>>w){if(w!="HIT"){getline(L,w);continue;}L>>f>>g>>h>>keep>>r>>missing;assert(r+missing<=30);if(r<24){++j;continue;}
  E S;for(U z=keep;z;z&=z-1)S.ins(J.rem(Z[__builtin_ctzll(z)]));assert(S.r<=10);if(S.r<10){++j;continue;}
  array<unsigned,64>Q{};
  for(U z=keep;z;z&=z-1){int k=__builtin_ctzll(z);U v=J.rem(Z[k]);unsigned t=0,b=0;
   for(int a=32;a>=0;a--)if(S.p[a]){if(v>>a&1)v^=S.p[a],t|=1u<<b;++b;}
   assert(v==0);Q[k]=t;
  }
  for(unsigned q=1;q<1024;q++){
   ++H;E K;U P=0;
   for(U z=keep;z;z&=z-1){int k=__builtin_ctzll(z);if(!__builtin_parity(q&Q[k])){K.ins(Z[k]);P|=1ull<<k;}}
   ++stat[K.r];if(K.r<24)continue;
   E B=K;for(U x:X)B.ins(x);assert(B.r<=29);
   ++passed;cout<<"Q3_HIT "<<j<<' '<<q<<' '<<P<<' '<<K.r<<' '<<B.r-K.r<<'\n';
  }
  ++j;
 }
 cout<<"SUMMARY charts "<<H<<" viable "<<passed<<endl;
 for(int r=0;r<=30;r++)if(stat[r])cout<<r<<' '<<stat[r]<<endl;
}
