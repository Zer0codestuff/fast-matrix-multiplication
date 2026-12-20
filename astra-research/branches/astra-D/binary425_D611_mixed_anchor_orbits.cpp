#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std; using U=uint32_t;
struct E{array<U,20>P{};int r=0;
 void ins(U x){while(x){int j=31-__builtin_clz(x); if(P[j])x^=P[j];else{P[j]=x;++r;return;}}}
 U rem(U x)const{while(x){int j=31-__builtin_clz(x);if(!P[j])return x;x^=P[j];}return 0;}
 bool has(U x)const{return !rem(x);}
};
U dy(U a,U b){U z=0;for(U u=a;u;u&=u-1)z|=b<<(5*__builtin_ctz(u));return z;}
using T=array<U,6>;using Pair=array<T,2>;
array<vector<T>,6> orb(int d){
 array<vector<T>,6>R;T A{};
 auto rec=[&](auto&&f,int n,int r)->void{
  if(n==6){R[r].push_back(A);return;}
  for(U x=1;x<(2u<<r)&&x<=(1u<<r);x++){
   if(x==(1u<<r)&&r==d)continue;
   if((n==2&&x==A[1])||(n==5&&x==A[4])||(n==3&&x==A[0]))continue;
   A[n]=x;f(f,n+1,r+(x==(1u<<r)));
  }
 };rec(rec,0,0);return R;
}
int main(int argc,char**argv){
 const int typ=stoi(argv[1]);assert(typ==3||typ==4);
 const int da=stoi(argv[2]),db=stoi(argv[3]);
 auto A=orb(4),B=orb(5);
 uint64_t raw=0,col=0,qr=0,slab=0,fibre=0,yes=0;
 array<uint64_t,9>h{};
 for(auto a:A[da])for(auto b:B[db]){
  ++raw;array<U,4>l{dy(a[0],b[1]),dy(a[0],b[2]),dy(a[3],b[4]),dy(a[3],b[5])};
  array<U,4>r{dy(a[1],b[0]),dy(a[2],b[0]),dy(a[4],b[3]),dy(a[5],b[3])};
  E W;for(U x:l)W.ins(x);for(U x:r)W.ins(x);
  E X,Y,Z;
  X.ins(l[0]^r[0]);Y.ins(l[2]^r[2]); Z.ins(l[1]^r[1]);Z.ins(l[3]^r[3]);
  E D;for(E u:{X,Y,Z})for(U x:u.P)D.ins(x);
  if(D.r!=X.r+Y.r+Z.r)continue;++col;
  bool q=false;
  if(typ==4)q=(W.r==D.r+4);
  else for(int i=0;i<2;i++)for(int j=2;j<4;j++){
   E G=D;G.ins(l[i]^l[j]);if(W.r==G.r+3)q=true;
  }
  if(!q)continue;++qr;
  // Projection through the entire two-dimensional support. Clean full evaluations
  // require projected dimension at least 8 (2x5) or 7 (4x3).
  if(da==2&&W.r>typ+2)continue;
  if(db==2&&W.r>typ+3)continue;
  ++slab;
  bool ok=true;
  for(U u=1;u<(1u<<da)&&ok;u++){
   int c=0;for(U v=1;v<(1u<<db);v++)if(W.has(dy(u,v)))++c;
   if(c>(typ==3?3:7))ok=false;
  }
  // For equal ghosts B3 is out from D610. Independent still allows B3/B4.
  if(typ==3)for(U v=1;v<(1u<<db)&&ok;v++){
   int c=0;for(U u=1;u<(1u<<da);u++)if(W.has(dy(u,v)))++c;
   if(c>3)ok=false;
  }
  if(!ok)continue;++fibre;++h[W.r];
  if(++yes<=2){
   cout<<"EX A";for(U x:a)cout<<' '<<x;
   cout<<" B";for(U x:b)cout<<' '<<x;
   cout<<" span "<<W.r<<" difference "<<D.r<<" colors "<<X.r<<' '<<Y.r<<' '<<Z.r<<endl;
  }
 }
 cout<<"SUMMARY type "<<typ<<" A "<<da<<' '<<A[da].size()<<" B "<<db<<' '<<B[db].size()<<" pairs "<<raw<<" colours "<<col<<" quot "<<qr<<" slabs "<<slab<<" fibres "<<fibre;
 for(int k=0;k<9;k++)if(h[k])cout<<" rank"<<k<<' '<<h[k];cout<<endl;
}
