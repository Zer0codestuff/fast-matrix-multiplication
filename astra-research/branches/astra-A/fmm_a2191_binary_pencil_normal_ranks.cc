#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
using namespace std;
constexpr unsigned Q=8192,L=Q-1;
unsigned short LOG[Q],EXP[2*L];
void initialize(){
  unsigned a=1;bool seen[Q]={};
  for(unsigned i=0;i<L;++i){
    assert(a&& !seen[a]);seen[a]=true; LOG[a]=i; EXP[i]=EXP[i+L]=a;
    a<<=1;
    if(a&Q)a^=Q+27; // t^13+t^4+t^3+t+1
  }
  assert(a==1);
}
unsigned normal_rank(const unsigned* a,const unsigned* b,const unsigned n,const unsigned m){
  unsigned short B[24][24];
  for(unsigned i=0;i<m;++i)for(unsigned j=0;j<n;++j)
      B[i][j]=(a[i]>>j&1)^((b[i]>>j&1)<<1);
  unsigned r=0;
  for(unsigned j=0;j<n&&r<m;++j){
    unsigned i=r;while(i<m&&!B[i][j])++i;if(i==m)continue;
    if(i!=r)for(unsigned k=j;k<n;++k)swap(B[i][k],B[r][k]);
    const unsigned inv=L-LOG[B[r][j]];
    for(unsigned u=r+1;u<m;++u)if(B[u][j]){
      const unsigned z=LOG[B[u][j]]+inv;
      for(unsigned k=j+1;k<n;++k)if(B[r][k]) B[u][k]^=EXP[(z>=L?z-L:z)+LOG[B[r][k]]];
    }
    ++r;
  }
  return r;
}
int main(int argc,char**argv){
  assert(argc==3);
  initialize();
  ifstream f(argv[1]);ofstream o(argv[2],ios::binary);
  unsigned N,m,n;f>>N>>m>>n;assert(N<=4096&&m<=12&&n<=12);
  static unsigned R[4096][24];
  for(unsigned i=0;i<N;++i)for(unsigned j=0;j<m;++j)f>>R[i][j];
  unsigned count=0;
  for(unsigned x=1;x<N;++x)for(unsigned y=x+1;y<N;++y)if(y<(x^y)){
    const unsigned r=normal_rank(R[x],R[y],n,m);
    o.put(r);++count;
  }
  cerr<<"exact normal ranks: "<<count<<"\n";
}
