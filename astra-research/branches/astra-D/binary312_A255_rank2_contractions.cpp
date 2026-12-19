#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using U=uint64_t;
struct B {
  array<U,5> w{};
  B operator^(const B&v) const {B z;for(int i=0;i<5;i++)z.w[i]=w[i]^v.w[i];return z;}
};
int main(int argc,char**argv){
  if(argc!=4 && argc!=5)return 1;
  int nr=stoi(argv[1]), nc=stoi(argv[2]), rem=stoi(argv[3]), n;cin>>n;
  vector<U>V(n);
  for(auto&v:V)cin>>v;
  if(nr>nc){
    for(auto&v:V){U z=0;for(int i=0;i<nr;i++)for(int j=0;j<nc;j++)if(v>>(i*nc+j)&1)z|=1ull<<(j*nr+i);v=z;}
    swap(nr,nc);cerr<<"transposed\n";
  }
  int m=1<<nr,q=1<<nc;
  vector<B> dim(m*q);
  for(int a=1;a<m;a++){
    vector<B>L(nc);for(int i=0;i<n;i++){
      U x=0;for(U y=a;y;y&=y-1)x^=(V[i]>>(nc*__builtin_ctzll(y)))&(q-1);
      for(;x;x&=x-1)L[__builtin_ctzll(x)].w[i>>6]|=1ull<<(i&63);
    }
    for(int b=1;b<q;b++){int j=__builtin_ctzll(b);dim[a*q+b]=dim[a*q+(b^(1<<j))]^L[j];}
  }
  int threshold=argc==5?stoi(argv[4]):2*rem+2, lo=n;long long ns=0, nt=0,c1=0,c2=0,nexact=0;
  for(int a=1;a<m;a++)for(int c=a+1;c<m;c++)if((a^c)>c){
    ns++;
    for(int b=1;b<q;b++){
      const B&X=dim[a*q+b];
      for(int d=1;d<q;d++)if(d!=b){
        const B&Y=dim[c*q+d];int w=0;
        for(int i=0;i<5;i++){w+=__builtin_popcountll(X.w[i]^Y.w[i]);if(w>threshold)break;}
        if(w>threshold)continue;
        if(w<2*rem){cerr<<"cannot occur: "<<w<<endl;return 2;}
        nexact++;
        if(w<lo)lo=w;
        if(w==2*rem)nt++;else if(w==2*rem+1)c1++;else c2++;
        cout<<a<<' '<<c<<' '<<b<<' '<<d<<' '<<w;
        for(int i=0;i<5;i++)cout<<' '<<(X.w[i]^Y.w[i]);
        cout<<'\n';
      }
    }
  }
  cerr<<"left-subspaces "<<ns<<" rank2 "<<ns*(q-1)*(q-2)<<" threshold "<<threshold<<" hits "<<nexact<<" sharp "<<nt<<" slack1 "<<c1<<" slack2 "<<c2<<" min reported "<<lo<<'\n';
}
