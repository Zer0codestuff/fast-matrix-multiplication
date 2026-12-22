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
 int d,r;cin>>d>>r;assert(d>0&&d<=64&&r>0);
 const int w=d*d;
 vector<vector<R>> uses(w);
 vector<vector<E>> B(r),C(r);
 vector<E> A;
 I budget=0;
 uint64_t updates=0,errors=0;
 for(int t=0;t<r;++t){
   I sums[3];
   for(int a=0;a<3;++a){
     vector<E>& z=a==0?A:(a==1?B[t]:C[t]);
     int n;cin>>n;assert(0<n&&n<=w);z.resize(n);
     int prev=-1;I maxabs=0;
     for(E&e:z){cin>>e.i>>e.c;assert(e.i>prev&&e.i<w&&e.c&&abs(e.c)<=1000000);prev=e.i;maxabs=max(maxabs,abs(e.c));}
     sums[a]=maxabs;
   }
   for(E a:A)uses[a.i].push_back({t,a.c});
   __int128 z=__int128(budget)+__int128(sums[0])*sums[1]*sums[2];assert(z<(I(1)<<62));budget=I(z);
 }
 assert(!cin.fail());
 vector<I> z(size_t(w)*w);
 for(int u=0;u<w;++u){
   fill(z.begin(),z.end(),0);
   for(R a:uses[u]){
      for(E b:B[a.t]){
         I k=a.c*b.c;
         const size_t offset=size_t(b.i)*w;
         for(E c:C[a.t])z[offset+c.i]+=k*c.c;
      }
      updates+=uint64_t(B[a.t].size())*C[a.t].size();
   }
   const int i=u/d,k=u%d;
   for(int j=0;j<d;++j)--z[size_t(k*d+j)*w+i*d+j];
   for(I x:z)if(x)++errors;
 }
 cout<<d<<" "<<r<<" "<<uint64_t(w)*w*w<<" "<<updates<<" "<<budget<<" "<<errors<<" "<<size_t(w)*w*sizeof(I)<<"\n";
 assert(!errors);
}
