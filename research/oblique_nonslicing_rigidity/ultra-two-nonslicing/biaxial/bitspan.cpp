// Reproducible exact rank over F_2 of simultaneous row/column sketches, no floating point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;
U rnd(U &s){U z=(s+=0x9e3779b97f4a7c15ull);z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;return z^(z>>31);}
int solve(int m,int p,int a,int c,int L,U seed,bool verbose){
 // Reduce uniform tensor duplicates via common factors.
 auto gm=gcd(m,a),gp=gcd(p,c);m/=gm;a/=gm;p/=gp;c/=gp;
 int D=m*p,W=(D+63)/64;vector<U> piv(D*W),v(W);vector<int> ys(p);int rk=0;
 if(verbose)cout<<"{\"core\":["<<m<<','<<p<<','<<a<<','<<c<<"],\"inflate\":["<<gm<<','<<gp<<"],\"calls\":[";
 for(int l=0;l<L;l++){
  vector<vector<int>> us(a,vector<int>(m)),bs(c,vector<int>(p));for(auto& u:us)for(auto& x:u)x=rnd(seed)&1;for(auto& b:bs)for(auto& x:b)x=rnd(seed)&1;
  if(verbose){if(l)cout<<',';cout<<'[';int sep=0;for(auto f:{us,bs}){if(sep++)cout<<',';cout<<'[';for(unsigned i=0;i<f.size();i++){if(i)cout<<',';cout<<'[';for(unsigned j=0;j<f[i].size();j++){if(j)cout<<',';cout<<f[i][j];}cout<<']';}cout<<']';}cout<<']';}
  for(const auto& u:us)for(const auto& b:bs){
   fill(v.begin(),v.end(),0);
   for(int i=0;i<m;i++)if(u[i])for(int j=0;j<p;j++)if(b[j]){int k=i*p+j;v[k/64]|=1ull<<(k%64);}
   for(int j=0;j<W;j++)while(v[j]){int k=j*64+__builtin_ctzll(v[j]);U*t=&piv[k*W];if(!t[j]){copy(v.begin()+j,v.end(),t+j);rk++;j=W;break;}for(int h=j;h<W;h++)v[h]^=t[h];}
  }
 }
 if(verbose)cout<<"],\"full\":"<<D<<",\"rank\":"<<rk<<"}\n";
 return rk*gm*gp;
}
int main(int argc,char**argv){if(argc==7){int m=stoi(argv[1]),p=stoi(argv[2]),a=stoi(argv[3]),c=stoi(argv[4]),L=stoi(argv[5]);return solve(m,p,a,c,L,stoull(argv[6]),true)==m*p?0:1;}
 if(argc!=4)return 2;ifstream f(argv[1]);int id,m,p,a,c,L,tries=stoi(argv[2]),limit=stoi(argv[3]),n=0;while(f>>id>>m>>p>>a>>c>>L){if(n==limit)break;int ub=m*p; for(int x=0;x<L;x++)for(int y=0;y<L-x;y++){int i=max(0,m-x*a),j=max(0,p-y*c);if(i&&j&&(L-x-y)*min(i,a)*min(j,c)<i*j)ub=0;}if(!ub)continue;n++;int mx=0,st=0;for(int u=1;u<=tries;u++){int v=solve(m,p,a,c,L,u,false);if(v>mx){mx=v;st=u;}if(mx==m*p)break;}cout<<id<<'\t'<<m<<'\t'<<p<<'\t'<<a<<'\t'<<c<<'\t'<<L<<'\t'<<mx<<'\t'<<m*p<<'\t'<<st<<'\n';}}
