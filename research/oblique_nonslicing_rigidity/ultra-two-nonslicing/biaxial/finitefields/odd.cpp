// Exact small prime-field pivoting; finite-field rank witnesses for balanced cores.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;using U=uint64_t;
U rnd(U &s){U z=(s+=0x9e3779b97f4a7c15ull);z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;return z^(z>>31);}
int R(int m,int p,int a,int c,int L,int q,U seed,bool verbose){
 int D=m*p,rank=0,target=min(D,L*a*c);static unsigned char mul[32][32],inv[32];for(int i=1;i<q;i++)for(int j=1;j<q;j++){mul[i][j]=(i*j)%q;if(mul[i][j]==1)inv[i]=j;}
 vector<unsigned char> A(D*D),z(D);vector<unsigned char>X(a*m),Y(c*p);
 if(verbose)cout<<"{\"core\":["<<m<<','<<p<<','<<a<<','<<c<<"],\"field\":"<<q<<",\"calls\":[";
 for(int l=0;l<L;l++){
  for(auto &x:X)x=rnd(seed)%q;
  for(auto &x:Y)x=rnd(seed)%q;
  if(verbose){if(l)cout<<',';cout<<"[[";for(int i=0;i<a*m;i++){if(i)cout<<',';cout<<int(X[i]);}cout<<"],[";for(int i=0;i<c*p;i++){if(i)cout<<',';cout<<int(Y[i]);}cout<<"]]";}
  for(int i=0;i<a;i++)for(int j=0;j<c;j++){
   for(int k=0;k<m;k++)for(int t=0;t<p;t++)z[k*p+t]=mul[X[i*m+k]][Y[j*p+t]];
   for(int k=0;k<D;k++)if(z[k]){auto *b=&A[k*D];if(!b[k]){auto *w=mul[inv[z[k]]];for(int h=k;h<D;h++)b[h]=w[z[h]];rank++;break;}
    auto *w=mul[z[k]];for(int h=k;h<D;h++){int t=int(z[h])-w[b[h]];z[h]=t+(t<0?q:0);}}
  }
  if(!verbose&&rank==target)return rank;
 }
 if(verbose)cout<<"],\"rank\":"<<rank<<",\"target\":"<<target<<"}\n";
 return rank;
}
int main(int argc,char**argv){if(argc==8){int m=stoi(argv[1]),p=stoi(argv[2]),a=stoi(argv[3]),c=stoi(argv[4]),L=stoi(argv[5]),q=stoi(argv[6]);return R(m,p,a,c,L,q,stoull(argv[7]),true)==min(m*p,L*a*c)?0:1;}
 if(argc!=3)return 2;ifstream f(argv[1]);int m,p,a,c,L,q,tries=stoi(argv[2]);while(f>>m>>p>>a>>c>>L>>q){int mx=0,st=0,tar=min(m*p,L*a*c);for(int i=1;i<=tries;i++){int v=R(m,p,a,c,L,q,i,false);if(v>mx){mx=v;st=i;}if(mx==tar)break;}cout<<m<<'\t'<<p<<'\t'<<a<<'\t'<<c<<'\t'<<L<<'\t'<<q<<'\t'<<mx<<'\t'<<tar<<'\t'<<st<<'\n';}
}
