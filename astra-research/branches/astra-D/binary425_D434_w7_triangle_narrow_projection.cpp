#define D376_LIBRARY
#include "binary425_D376_w8_B3_weight4_projected_occupancy.cpp"
using Arr=array<U,4>;
struct Tag{U a,b; array<U,16>Z{};};
struct Narrow{
 Arr a,b;E K;vector<Tag> ts;int raw=0;uint64_t c0=0,c1=0,c2=0,c3=0;
 Narrow(Arr a,Arr b):a(a),b(b){
  for(int i=0;i<4;i++)K.ins(pm(a[i],b[i],3));
  if(K.r!=4)return;
  for(U aa=1;aa<16;aa++)for(U bb=1;bb<8;bb++)if(!K.rem(pm(aa,bb,3))){
   Tag T{aa,bb,{}};for(U u=1;u<16;u++)T.Z[u]=K.rem(pm(u,bb,3));ts.push_back(T);
  }
  for(U f=1;f<16;f++){E L;
   for(const auto&t:ts){U q=pm(t.a,t.b,3),v=0;
    for(U j=1;j<16;j++){U w=0;for(int i=0;i<4;i++)if(j>>i&1)w^=pm(a[i],b[i],3);if(w==q){v=j;break;}}
    assert(v);
    if(!__builtin_parity(v&f))L.ins(q);
   }
   raw+=L.r==3;
  }
 }
};
vector<Narrow> narrow(){
 vector<Narrow> out;
 for(U bc:{9,11,15}){
  for(U ac=0;ac<16;ac++)if(!ac||__builtin_popcount(ac)>=2){
   // The pair of relation supports classifies the ordered geometry up to basis maps.
   // Permuting all four tags preserves both supports; keep one (size, intersection) pair.
   bool repeat=false;
   for(U j=1;j<ac;j++)if(__builtin_popcount(j)==__builtin_popcount(ac)&&__builtin_popcount(j&bc)==__builtin_popcount(ac&bc)){repeat=true;break;}
   if(repeat)continue;
   Arr a{1,2,4,8},b{1,2,4,bc^8};
   if(ac){int p=31-__builtin_clz(ac);int k=0;for(int j=0;j<4;j++)if(j!=p)a[j]=1u<<k++;a[p]=0;for(int j=0;j<4;j++)if((ac>>j&1)&&j!=p)a[p]^=a[j];}
   Narrow N(a,b);if(N.K.r==4&&N.raw)out.push_back(N);
  }
 }
 return out;
}
struct Geometry{
 array<array<U,16>,3>Z{};U mask=0;int q=0;
 Geometry(const Sub&a,const Sub&b){
  for(int d=0;d<3;d++)if(a.P[d]&&b.P[d]){
   ++q;
   for(U p=a.P[d];p;p&=p-1)for(U s=b.P[d];s;s&=s-1){
    U u=__builtin_ctz(p),v=__builtin_ctz(s);assert(!Z[d][u^v]&&u!=v);Z[d][u^v]=u;mask|=1u<<(u^v);
   }
  }
 }
};
unsigned pop(U u){return __builtin_popcount(u);}
#ifndef D434_LIBRARY
int main(int argc,char**argv){
 int da=stoi(argv[1]),lo=stoi(argv[2]),hi=stoi(argv[3]),verbose=stoi(argv[4]);
 vector<Sub>A,B;vector<U>V;for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 gen(A,V,da);if(da==4)B=A;else gen(B,V,8-da);
 auto T=narrow();cout<<"ATLAS "<<da<<' '<<A.size()<<' '<<B.size()<<" narrow "<<T.size()<<endl;
 for(size_t j=0;j<T.size();j++){
  cout<<"TYPE "<<j;for(U a:T[j].a)cout<<' '<<a;for(U a:T[j].b)cout<<' '<<a;
  cout<<" tags "<<T[j].ts.size()<<" cuts "<<T[j].raw<<'\n';
 }
 uint64_t pairs=0,nonzero=0;
 for(int i=lo;i<int(A.size())&&i<hi;i++){
  for(int j=0;j<int(B.size())&&(da!=4||j<i);j++){
   if(A[i].meet(B[j]))continue;++pairs;
   Geometry G(A[i],B[j]);if(!G.mask)continue;++nonzero;
   for(size_t k=0;k<T.size();k++){auto&F=T[k];
    int count=0;E L;
    for(const auto&t:F.ts)if(G.mask>>t.a&1){for(int q=0;q<3;q++)if(U a=G.Z[q][t.a]){
      U z=t.Z[a];if(z){++count;L.ins(z);}
    }}
    if(count<7){++F.c0;continue;}
    if(L.r<7){++F.c1;continue;}
    ++F.c2;
    if(verbose)cout<<"PASS "<<k<<' '<<i<<' '<<j<<" count "<<count<<" rank "<<L.r<<'\n';
   }
  }
  if(i%100==99)cout<<"progress "<<i+1<<" pairs "<<pairs<<" nonzero "<<nonzero<<endl;
 }
 cout<<"SUMMARY "<<da<<" range "<<lo<<' '<<hi<<" pairs "<<pairs<<" nonzero "<<nonzero;
 for(size_t k=0;k<T.size();k++)cout<<" type "<<k<<' '<<T[k].c0<<' '<<T[k].c1<<' '<<T[k].c2;
 cout<<endl;
}
#endif
