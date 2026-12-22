#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdlib>
using namespace std;
using I=int64_t;
struct E {int i;I c;};
int main(){
 int m,n,p,r; cin>>m>>n>>p>>r;
 int d[]={m*n,n*p,m*p};
 vector<I> z(size_t(d[0])*d[1]*d[2]);
 vector<E> a[3]; I budget=0;uint64_t sparse_ops=0;
 for(int k=0;k<r;++k){
  I w[3];
  for(int s=0;s<3;++s){
    int len;cin>>len;assert(0<len&&len<=d[s]);
    a[s].resize(len);w[s]=0;int last=-1;
    for(E &e:a[s]){cin>>e.i>>e.c;assert(-1000000<=e.c && e.c<=1000000);assert(e.i>last&&e.i<d[s]&&e.c);last=e.i;w[s]=max(w[s],abs(e.c));}
  }
  __int128 h=__int128(w[0])*w[1]*w[2]+budget;assert(h<(I(1)<<62));budget=I(h);
  for(E x:a[0]) for(E y:a[1]) for(E v:a[2]){
      z[(size_t(x.i)*d[1]+y.i)*d[2]+v.i]+=x.c*y.c*v.c;
      ++sparse_ops;
  }
 }
 assert(!cin.fail());
 for(int i=0;i<m;++i)for(int j=0;j<n;++j)for(int k=0;k<p;++k)
     --z[(size_t(i*n+j)*d[1]+j*p+k)*d[2]+i*p+k];
 int bad=0;I maxabs=0;
 for(I h:z)if(h){++bad;maxabs=max(maxabs,abs(h));}
 cout<<m<<" "<<n<<" "<<p<<" "<<r<<" "<<z.size()<<" "<<sparse_ops<<" "<<budget<<" "<<bad<<" "<<maxabs<<"\n";
 assert(!bad);
}
