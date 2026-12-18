// Two projective images, streaming over the minimum member. O(n^2) time, O(n) memory.
#include <array>
#include <cstdio>
#include <algorithm>
#include <vector>
#include <stdint.h>
using U=uint64_t;
using P=std::array<U,3>;
const U p[2]={65521,65519};
std::vector<U> inv[2];
U coord(U a,U b,U c,U d,U m){return (a*b+m*m-c*d)%m;}
U line(P a,P b,unsigned z){
  U m=p[z];
  P w={coord(a[1],b[2],a[2],b[1],m),coord(a[2],b[0],a[0],b[2],m),coord(a[0],b[1],a[1],b[0],m)};
  for(int j=0;j<3;j++)if(w[j]){
    U d=inv[z][w[j]],out=0;
    for(int k=0;k<3;k++)if(j!=k)out=m*out+(d*w[k])%m;
    return out+j*m*m+1;
  }
  return 0;
}
struct Edge{U x,y; unsigned j;};
int main(){
  unsigned n;if(scanf("%u",&n)!=1)return 1;
  std::vector<std::array<P,2>> A(n);std::vector<unsigned> cnt(n);
  for(unsigned i=0;i<n;++i){if(scanf("%u",&cnt[i])!=1)return 2;for(auto &u:A[i])for(auto &z:u)if(scanf("%llu",&z)!=1)return 3;}
  for(int j=0;j<2;j++){
    U m=p[j]; inv[j].resize(m);inv[j][1]=1;for(U i=2;i<m;i++)inv[j][i]=m-(m/i)*inv[j][m%i]%m;
  }
  std::vector<Edge> v;v.reserve(n);
  for(unsigned i=0;i<n;++i){
    v.clear();
    for(unsigned j=i+1;j<n;++j){
      U x=line(A[i][0],A[j][0],0),y=line(A[i][1],A[j][1],1);
      if(x&&y)v.push_back({x,y,j});
      else fprintf(stderr,"%u %u\n",i,j);
    }
    std::sort(v.begin(),v.end(),[](auto const&a,auto const&b){return a.x<b.x||(a.x==b.x&&a.y<b.y);});
    for(size_t j=0,k;j<v.size();j=k){
      unsigned total=cnt[i]+cnt[v[j].j];
      for(k=j+1;k<v.size()&&v[k].x==v[j].x&&v[k].y==v[j].y;++k) total+=cnt[v[k].j];
      if(k-j<2||total<5)continue;
      printf("%u",i);for(auto t=j;t<k;++t)printf(" %u",v[t].j); puts("");
    }
  }
}
