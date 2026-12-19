// Search exact F2 certificates for balanced uniform product-space sketches.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;
U rnd(U &s){U z=(s+=0x9e3779b97f4a7c15ull);z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;return z^(z>>31);}
vector<U> sub(int n,int d,U&seed){vector<U>piv(n),out;for(int i=0;i<d;i++){for(;;){U z=rnd(seed)&((1ull<<n)-1),t=z;while(t){int j=__builtin_ctzll(t);if(!piv[j]){piv[j]=t;out.push_back(z);break;}t^=piv[j];}if(t)break;}}return out;}
int solve(int m,int p,int a,int c,int L,U seed,bool verbose){
 int D=m*p,W=(D+63)/64;vector<U> piv(D*W),v(W);int rk=0,tar=min(D,L*a*c);
 if(verbose)cout<<"{\"core\":["<<m<<','<<p<<','<<a<<','<<c<<"],\"calls\":[";
 for(int l=0;l<L;l++){
  auto X=sub(m,a,seed),Y=sub(p,c,seed);
  if(verbose){if(l)cout<<',';cout<<"[[";for(int i=0;i<a;i++){if(i)cout<<',';cout<<X[i];}cout<<"],[";for(int i=0;i<c;i++){if(i)cout<<',';cout<<Y[i];}cout<<"]]";}
  for(U x0:X)for(U y0:Y){fill(v.begin(),v.end(),0);for(U x=x0;x;x&=x-1){int i=__builtin_ctzll(x);for(U y=y0;y;y&=y-1){int j=__builtin_ctzll(y),k=i*p+j;v[k/64]|=1ull<<(k%64);}}
   bool found=false;for(int j=0;j<W&&!found;j++)while(v[j]){int k=j*64+__builtin_ctzll(v[j]);U*t=&piv[k*W];if(!t[j]){copy(v.begin()+j,v.end(),t+j);rk++;found=true;break;}for(int h=j;h<W;h++)v[h]^=t[h];}
  }
  if(!verbose&&rk==tar)return rk;
 }
 if(verbose)cout<<"],\"target\":"<<tar<<",\"rank\":"<<rk<<"}\n";
 return rk;
}
int main(int argc,char**argv){if(argc==7){int m=stoi(argv[1]),p=stoi(argv[2]),a=stoi(argv[3]),c=stoi(argv[4]),L=stoi(argv[5]);return solve(m,p,a,c,L,stoull(argv[6]),true)==min(m*p,L*a*c)?0:1;}
 if(argc!=4)return 2;ifstream f(argv[1]);int m,p,a,c,L,tries=stoi(argv[2]),limit=stoi(argv[3]),n=0;while(f>>m>>p>>a>>c>>L){if(n==limit)break;n++;int mx=0,st=0,tar=min(m*p,L*a*c);for(int u=1;u<=tries;u++){int v=solve(m,p,a,c,L,u,false);if(v>mx){mx=v;st=u;}if(mx==tar)break;}cout<<m<<'\t'<<p<<'\t'<<a<<'\t'<<c<<'\t'<<L<<'\t'<<mx<<'\t'<<tar<<'\t'<<st<<'\n';}}
