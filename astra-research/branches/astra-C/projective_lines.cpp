#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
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
struct Edge{U x,y; unsigned a,b;};
int main(){
  int n;if(scanf("%d",&n)!=1)return 1;
  std::vector<std::array<P,2>> A(n);
  for(auto &t:A)for(auto &u:t)for(auto &z:u)if(scanf("%llu",&z)!=1)return 2;
  for(int j=0;j<2;j++){
    U m=p[j]; inv[j].resize(m);inv[j][1]=1;for(U i=2;i<m;i++)inv[j][i]=m-(m/i)*inv[j][m%i]%m;
  }
  std::vector<Edge> v; v.reserve(U(n)*(n-1)/2);
  for(unsigned i=0;i<unsigned(n);i++)for(unsigned j=0;j<i;j++){
    U x=line(A[i][0],A[j][0],0),y=line(A[i][1],A[j][1],1);
    if(x&&y)v.push_back({x,y,j,i});
  }
  std::sort(v.begin(),v.end(),[](auto const&a,auto const&b){return a.x<b.x||(a.x==b.x&&a.y<b.y);});
  for(size_t i=0,j;i<v.size();i=j){
    for(j=i+1;j<v.size()&&v[j].x==v[i].x&&v[j].y==v[i].y;j++);
    if(j-i<3)continue;
    std::vector<unsigned> idx;
    for(size_t k=i;k<j;k++){idx.push_back(v[k].a);idx.push_back(v[k].b);}
    std::sort(idx.begin(),idx.end());idx.erase(std::unique(idx.begin(),idx.end()),idx.end());
    for(auto k:idx)printf("%u ",k);
    puts("");
  }
}
