#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using U=uint64_t;using V=__uint128_t;
int lead(V a){U h=U(a>>64);return h?127-__builtin_clzll(h):63-__builtin_clzll(U(a));}
V dy(unsigned a,unsigned b){V x=0;for(;a;a&=a-1)x|=V(b)<<(10*__builtin_ctz(a));return x;}
struct R80{
 array<V,80>P{};array<U,80>C{};int r=0;
 void insert(V v,U c){for(;v;){int i=lead(v);if(P[i])v^=P[i],c^=C[i];else{P[i]=v;C[i]=c;++r;return;}}assert(!c);}
 pair<V,U>reduce(V v)const{V q=0;U c=0;for(;v;){int i=lead(v);if(P[i])v^=P[i],c^=C[i];else{V bit=V(1)<<i;q|=bit;v^=bit;}}return {q,c};}
};
struct E{
 array<U,33> p{};int r=0;
 void ins(U u){while(u){int j=63-__builtin_clzll(u);if(p[j])u^=p[j];else{p[j]=u;++r;return;}}}
 U rem(U u)const{for(int j=32;j>=0;j--)if(u>>j&1)u^=p[j];return u;}
};
struct Chart{
 vector<U>Z;array<U,20>X{}; vector<pair<unsigned,unsigned>>UV;
 Chart(const array<array<unsigned,3>,33>&S){
  R80 R;for(int i=0;i<33;i++){R.insert(dy(S[i][0],S[i][1]),1ull<<i);for(int j=0;j<20;j++)if(S[i][2]>>j&1)X[j]|=1ull<<i;}
  assert(R.r==33);
  for(int j=0;j<20;j++){
   V a=0,b=0;for(U u=X[j];u;u&=u-1){const auto&f=S[__builtin_ctzll(u)];a^=dy(f[0],f[1]);}
   for(int k=0;k<2;k++)b|=V(1)<<(10*(2*(j%4)+k)+5*k+j/4);assert(a==b);
  }
  for(unsigned a=1;a<256;a++){
   array<V,80>P{};array<unsigned,80>C{};array<U,10>Z0{};vector<unsigned>N;
   for(int k=0;k<10;k++){
    auto [x,z]=R.reduce(dy(a,1u<<k));Z0[k]=z;unsigned c=1u<<k;
    for(;x;){int i=lead(x);if(P[i])x^=P[i],c^=C[i];else{P[i]=x;C[i]=c;break;}}
    if(!x)N.push_back(c);
   }
   for(unsigned u=1;u<(1u<<N.size());u++){
    unsigned b=0;for(unsigned q=u;q;q&=q-1)b^=N[__builtin_ctz(q)];assert(b);U w=0;
    for(unsigned q=b;q;q&=q-1)w^=Z0[__builtin_ctz(q)];assert(w);Z.push_back(w);UV.emplace_back(a,b);
   }
  }
 }
};
#ifndef D384_LIBRARY
int main(int argc,char**argv){
 const int threshold=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);array<array<unsigned,3>,33>S{};
 uint64_t charts=0,allpairs=0,allspaces=0,hits=0,hitseeds=0;
 int id;
 while(cin>>id){
  for(auto&t:S)assert(cin>>t[0]>>t[1]>>t[2]);if(id<lo||id>=hi)continue;
  Chart C(S);const int m=int(C.Z.size());assert(m<63);
  E J;for(U x:C.X)J.ins(x);assert(J.r==20);
  vector<int>Q;for(U z:C.Z){U q=J.rem(z);unsigned y=0,d=0;for(int j=0;j<33;j++)if(!J.p[j])y|=((q>>j)&1)<<d++;assert(d==13);Q.push_back(y);}
  const int cap=m-threshold;array<U,8192>M{};vector<int>A;
  for(int f=1;f<8192;f++){
   U z=0;for(int j=0;j<m;j++)if(__builtin_parity(unsigned(f)&Q[j]))z|=1ull<<j;M[f]=z;
   if(__builtin_popcountll(z)<=cap)A.push_back(f);
  }
  const U mask=(1ull<<m)-1;uint64_t pairs=0,spaces=0,sol=0;
  for(size_t a=0;a<A.size();a++)for(size_t b=a+1;b<A.size();b++){
   const int f=A[a],g=A[b];if((f^g)<g)continue;const U B=M[f]|M[g];if(__builtin_popcountll(B)>cap)continue;++pairs;
   for(size_t d=b+1;d<A.size();d++){
    const int h=A[d];if(h<=(f^g)||(h^f)<h||(h^g)<h||(h^f^g)<h)continue;
    const U F=B|M[h];if(__builtin_popcountll(F)>cap)continue;++spaces;
    E P;for(U Z=mask^F;Z;Z&=Z-1)P.ins(C.Z[__builtin_ctzll(Z)]);
    if(P.r<threshold)continue;assert(P.r<=30);auto T=P;for(U x:C.X)T.ins(x);assert(T.r<=30&&T.r>P.r);
    ++sol;cout<<"HIT "<<id<<' '<<m<<' '<<f<<' '<<g<<' '<<h<<' '<<(mask^F)<<' '<<P.r<<' '<<T.r-P.r<<'\n';
   }
  }
  ++charts;allpairs+=pairs;allspaces+=spaces;hits+=sol;hitseeds+=sol>0;
  if(id%30==29)cout<<"progress "<<id+1<<" scopes "<<charts<<" pairs "<<allpairs<<" spaces "<<allspaces<<" hits "<<hits<<endl;
 }
 cout<<"SUMMARY charts "<<charts<<" pairs "<<allpairs<<" spaces "<<allspaces<<" hits "<<hits<<" hitseeds "<<hitseeds<<endl;
}

#endif
