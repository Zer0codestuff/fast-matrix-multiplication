#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
using namespace std;
using u=uint64_t;
int main(int argc,char**argv){
 int k=argc>1?stoi(argv[1]):7;assert(k>=0&&k<=32);
 array<array<int,3>,32>L{};array<array<u,8>,3>P{};array<array<u,3>,32>M{};
 for(int i=0;i<32;i++)for(int j=0;j<3;j++){cin>>L[i][j];assert(L[i][j]>=0&&L[i][j]<8);P[j][L[i][j]]|=1ull<<i;}
 for(int i=0;i<32;i++)for(int j=0;j<3;j++)M[i][j]=P[j][L[i][j]];
 array<long long,33>hist{};map<u,long long>C;
 if(k==0){cout<<"0 0 1\n";return 0;}
 u U=(1ull<<k)-1,goal=1ull<<32;long long N=0;
 while(U<goal){
  u V=U;
  for(bool again=true;again&&V;){
   again=false;
   for(u v=V;v;v&=v-1){int i=__builtin_ctzll(v);u b=1ull<<i;int nf=0;
    for(auto M0:M[i])nf+=(M0&V)==b;
    if(nf>=2){V^=b;again=true;break;}
   }
  }
  hist[__builtin_popcountll(V)]++;if(V)C[V]++;
  ++N;u a=U&-U,b=U+a;U=(((U^b)>>2)/a)|b;
 }
 cout<<"total "<<N<<" histogram";for(int j=0;j<=32;j++)if(hist[j])cout<<" "<<j<<":"<<hist[j];cout<<"\n";
 for(auto [q,v]:C)cout<<q<<" "<<__builtin_popcountll(q)<<" "<<v<<"\n";
}
