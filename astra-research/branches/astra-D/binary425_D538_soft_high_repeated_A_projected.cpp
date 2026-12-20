#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <map>
using namespace std;using U=uint32_t;
struct E{
 array<U,15>P{};int n=0;
 bool ins(U u){while(u){int j=31-__builtin_clz(u);if(P[j])u^=P[j];else{P[j]=u;++n;return true;}}return false;}
 U rem(U u)const{for(int j=14;j>=0;j--)if(u>>j&1)u^=P[j];return u;}
};
U pm(U a,U b){U z=0;for(int j=0;j<3;j++)if(a>>j&1)z|=b<<(5*j);return z;}
vector<array<U,2>> pairs(){
 vector<array<U,2>>B;
 for(U a=1;a<32;a++)for(U b=a+1;b<32;b++)if((a^b)>b)B.push_back({a,b});
 assert(B.size()==155);return B;
}
struct Solve{
 array<U,5>A;array<U,3>B;
 uint64_t charts=0,rank10=0,row=0,col=0,fib=0,pass=0;
 map<int,uint64_t>hist;
 explicit Solve(int type):A(type?array<U,5>{3,3,5,7,7}:array<U,5>{1,2,5,5,6}),B(type?array<U,3>{2,4,6}:array<U,3>{3,4,7}){}
 void check(array<U,2>p,U b,array<U,2>q,bool log){
  ++charts;
  array<U,10>u{A[0],A[1],A[2],A[3],A[4],B[0],B[0],B[1],B[2],B[2]};
  array<U,10>v{1,2,4,8,16,p[0],p[1],b,q[0],q[1]};
  E L;for(int j=0;j<10;j++)L.ins(pm(u[j],v[j]));if(L.n!=10)return;++rank10;
  for(U f=1;f<8;f++){
   E P;for(int j=0;j<10;j++)if(__builtin_parity(f&u[j]))P.ins(v[j]);if(P.n!=5)return;
  }
  ++row;
  for(U f=1;f<32;f++){
   E P;for(int j=0;j<10;j++)if(__builtin_parity(f&v[j]))P.ins(u[j]);if(P.n!=3)return;
  }
  ++col;
  array<U,8>T{};
  for(U u=1;u<8;u++)for(U v=1;v<32;v++)if(!L.rem(pm(u,v)))T[u]|=1u<<v;
  for(U a=1;a<8;a++)if(__builtin_popcount(T[a])>3)return;++fib;
  E P=L;
  array<E,8> V;
  for(U a=1;a<8;a++)for(U b:{1u,2u,4u,8u,16u})V[a].ins(L.rem(pm(a,b)));
  for(U a=1;a<8;a++)for(U u=T[a];u;u&=u-1){
    const U b=__builtin_ctz(u);
    for(U c=1;c<8;c++){U w=L.rem(pm(c,b));if(w&&!V[a].rem(w))P.ins(w);}
  }
  ++hist[P.n-10];
  if(P.n==15){++pass;if(log)cout<<"PASS "<<p[0]<<' '<<p[1]<<' '<<b<<' '<<q[0]<<' '<<q[1]<<", counts "<<__builtin_popcount(T[1])<<' '<<__builtin_popcount(T[2])<<' '<<__builtin_popcount(T[3])<<' '<<__builtin_popcount(T[4])<<' '<<__builtin_popcount(T[5])<<' '<<__builtin_popcount(T[6])<<' '<<__builtin_popcount(T[7])<<'\n';}
 }
};
int main(int argc,char**argv){
 int t=stoi(argv[1]);auto P=pairs();Solve S(t);
 for(auto u:P)for(U v=1;v<32;v++)for(auto w:P)S.check(u,v,w,true);
 cout<<"SUMMARY "<<t<<" charts "<<S.charts<<" rank10 "<<S.rank10<<" row "<<S.row<<" col "<<S.col<<" fiber "<<S.fib<<" pass "<<S.pass;
 for(auto [r,n]:S.hist)cout<<" rank "<<r<<' '<<n;
 cout<<endl;
}
