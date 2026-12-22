#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdlib>
using namespace std;
using I=int64_t;
struct E{int i;I c;};
struct R{int t;I c;};
int main(){
 int d,e,f,r;cin>>d>>e>>f>>r;assert(d>0&&e>0&&f>0&&d<=96&&e<=96&&f<=96&&r>0);
 const int A0=d*e,B0=e*f,C0=d*f;
 vector<vector<R>> uses(A0);
 vector<vector<E>> B(r),C(r);
 vector<E> A;
 I budget=0;
 uint64_t updates=0,errors=0;
 I maxerr=0;
 for(int t=0;t<r;++t){
   I sums[3];const int cap[3]={A0,B0,C0};
   for(int a=0;a<3;++a){
     vector<E>& z=a==0?A:(a==1?B[t]:C[t]);
     int n;cin>>n;assert(0<n&&n<=cap[a]);z.resize(n);
     int prev=-1;I maxabs=0;
     for(E&e:z){cin>>e.i>>e.c;assert(e.i>prev&&e.i<cap[a]&&e.c&&abs(e.c)<=1000000);prev=e.i;maxabs=max(maxabs,abs(e.c));}
     sums[a]=maxabs;
   }
   for(E a:A)uses[a.i].push_back({t,a.c});
   __int128 z=__int128(budget)+__int128(sums[0])*sums[1]*sums[2];assert(z<(I(1)<<62));budget=I(z);
 }
 assert(!cin.fail());
 vector<I> z(size_t(B0)*C0);
 for(int u=0;u<A0;++u){
   fill(z.begin(),z.end(),0);
   for(R a:uses[u]){
      for(E b:B[a.t]){
         I k=a.c*b.c;
         const size_t offset=size_t(b.i)*C0;
         for(E c:C[a.t])z[offset+c.i]+=k*c.c;
      }
      updates+=uint64_t(B[a.t].size())*C[a.t].size();
   }
   const int i=u/e,k=u%e;
   for(int j=0;j<f;++j)--z[size_t(k*f+j)*C0+i*f+j];
   for(I x:z)if(x){++errors;maxerr=max(maxerr,abs(x));}
 }
 cout<<d<<" "<<e<<" "<<f<<" "<<r<<" "<<uint64_t(A0)*B0*C0<<" "<<updates<<" "<<budget<<" "<<errors<<" "<<maxerr<<"\n";
 assert(!errors);
}
