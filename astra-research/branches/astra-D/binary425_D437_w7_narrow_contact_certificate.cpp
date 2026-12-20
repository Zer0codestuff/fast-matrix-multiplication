#define D434_LIBRARY
#include "binary425_D434_w7_triangle_narrow_projection.cpp"
#include <sstream>
// Contact-only replay. No assumptions on affine lifts, signs of highs, or ghost position beyond its raw narrow mixed tag.
struct Men{U a=0,b=0;};
vector<Men> menus(const Narrow&N){
 vector<Men> M;
 for(U mask=1;mask<16;mask++){
  vector<U> low,high;
  for(U j=1;j<16;j++){
   U r=0;for(int k=0;k<4;k++)if(j>>k&1)r^=pm(N.a[k],N.b[k],3);
   bool dy=(r!=0);U b=0,a=0;
   for(int k=0;k<4;k++)if(U q=r>>(3*k)&7){if(b&&b!=q)dy=false;b=q;a|=1u<<k;}
   if(!dy)continue;
   if(__builtin_parity(mask&j))high.push_back(r);else low.push_back(r);
  }
  E L;for(U u:low)L.ins(u);if(L.r!=3)continue;
  Men c;
  for(U r:high){U a=0,b=0;for(int k=0;k<4;k++)if(U q=(r>>(3*k))&7){a|=1u<<k;b=q;}c.a|=1u<<a;c.b|=1u<<b;}
  M.push_back(c);
 }
 return M;
}
int main(int argc,char**argv){
 int d=stoi(argv[1]);vector<Sub>A,B;vector<U>V;
 for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 gen(A,V,d);if(d==4)B=A;else gen(B,V,8-d);
 auto T=narrow();vector<vector<Men>> M;for(auto&f:T){auto J=menus(f);assert(J.size()==unsigned(f.raw));M.push_back(J);}
 string s;uint64_t total=0;array<uint64_t,5>C{};
 while(getline(cin,s))if(s.starts_with("PASS ")){
  int k,i,j;istringstream I(s.substr(5));I>>k>>i>>j;assert(I);++total;
  for(int h=0;h<(d==4?2:1);h++){
   auto&a=h?B[j]:A[i];auto&b=h?A[i]:B[j];assert(!a.meet(b));
   U P=a.P[0]|a.P[1]|a.P[2],Q=b.P[0]|b.P[1]|b.P[2];
   for(auto m:M[k]){
    ++C[0];if(!(m.a&Q))continue;++C[1];
    // T1--T2 and T0--T1 both require a shared A. The only possible
    // extra A ray in T1's physical menu is the rank-one kernel ghost.
    for(U g=1;g<16;g++)if((m.a&(P|1u<<g))&&(Q&(P|1u<<g))){
     ++C[2];for(U b=1;b<8;b++)if(m.b>>b&1){
      ++C[3];if(!T[k].K.rem(pm(g,b,3)))continue;++C[4];
     }
    }
   }
  }
 }
 cout<<"SUMMARY "<<d<<" charts "<<total<<" cuts "<<C[0]<<" T0T2 "<<C[1]<<" T0T1-and-T1T2 "<<C[2]<<" raw-ghost "<<C[3]<<" ghost-outside "<<C[4]<<endl;
}
