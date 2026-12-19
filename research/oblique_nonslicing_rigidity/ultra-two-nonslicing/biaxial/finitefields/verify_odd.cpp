// Independent transposed and reverse-pivot replay of every stored odd-field certificate.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;using W=uint64_t;
struct Rng{W x;W next(){x+=UINT64_C(0x9e3779b97f4a7c15);W y=x;y^=y>>30;y*=UINT64_C(0xbf58476d1ce4e5b9);y^=y>>27;y*=UINT64_C(0x94d049bb133111eb);return y^(y>>31);}};
int main(int argc,char**argv){if(argc!=2)return 2;ifstream f(argv[1]);int m,p,a,c,L,q,reported,want,seed,cnt=0;uint64_t checks=0;
 while(f>>m>>p>>a>>c>>L>>q>>reported>>want>>seed){if(reported!=want||want!=min(m*p,L*a*c)||seed<1)return 3;Rng rng{W(seed)};vector<vector<unsigned char>> X(L,vector<unsigned char>(m*a)),Y(L,vector<unsigned char>(p*c));for(int l=0;l<L;l++){for(auto &u:X[l])u=rng.next()%q;for(auto &v:Y[l])v=rng.next()%q;}
  int rows=m*p,S=L*a*c;vector<unsigned char>M(rows*S);for(int col=0;col<p;col++)for(int row=0;row<m;row++)for(int l=0;l<L;l++)for(int i=0;i<a;i++)for(int j=0;j<c;j++)M[(col*m+row)*S+l*a*c+i*c+j]=X[l][i*m+row]*Y[l][j*p+col]%q;
  int r=rows-1;unsigned char sub[32][32][32];for(int c0=0;c0<q;c0++)for(int x=0;x<q;x++)for(int y=0;y<q;y++)sub[c0][x][y]=(x+q*q-c0*y)%q;
  // Read each column descending and eliminate upwards (opposite orientation and pivot convention).
  for(int j=S-1;j>=0&&r>=0;j--){int i=r;while(i>=0&&!M[i*S+j])i--;if(i<0)continue;for(int z=0;z<=j;z++)swap(M[i*S+z],M[r*S+z]);int c0=M[r*S+j],iv=1;while(iv*c0%q!=1)iv++;
   for(int i0=0;i0<r;i0++){int u=M[i0*S+j];if(!u)continue;auto &g=sub[u*iv%q];for(int h=0;h<=j;h++)M[i0*S+h]=g[M[i0*S+h]][M[r*S+h]];}r--;
  }
  if(rows-1-r!=want){cerr<<m<<' '<<p<<' '<<a<<' '<<c<<' '<<L<<' '<<q<<' '<<seed<<" failed\n";return 1;}checks+=uint64_t(rows)*S;cnt++;
 }
 cout<<"{\"witnesses\":"<<cnt<<",\"matrix_entries_checked\":"<<checks<<",\"violations\":0}\n";
}
