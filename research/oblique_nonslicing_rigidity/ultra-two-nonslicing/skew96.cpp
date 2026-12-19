// Exhaust every three-skew-domino partition of the 2-by-2-by-2 grid.
// Supports the pinned rational rank-cost table, not a rank lower bound.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
using namespace std;
constexpr int M=97;
int R[M][M][M]{};
int main(int argc,char**argv){if(argc!=2)return 2;ifstream f(argv[1]);int a,b,c,r,id;while(f>>a>>b>>c>>r>>id){array<int,3>s{a,b,c};do{R[s[0]][s[1]][s[2]]=r;}while(next_permutation(s.begin(),s.end()));}
uint64_t tests=0;int wins=0;cout<<"m\tn\tp\treference\tbest_proper\tx\ty\tz\n";
for(int m=2;m<M;m++)for(int n=m;n<M;n++)for(int p=n;p<M;p++){
int best=1000000000,X=0,Y=0,Z=0;
for(int x=1;x<m;x++)for(int y=1;y<n;y++)for(int z=1;z<p;z++){
const int v=R[m][y][z]+R[x][n][p-z]+R[m-x][n-y][p]+R[x][n-y][z]+R[m-x][y][p-z];tests++;if(v<best){best=v;X=x;Y=y;Z=z;}}
if(best<R[m][n][p])wins++;
cout<<m<<'\t'<<n<<'\t'<<p<<'\t'<<R[m][n][p]<<'\t'<<best<<'\t'<<X<<'\t'<<Y<<'\t'<<Z<<'\n';}
cerr<<tests<<" substitutions; "<<wins<<" improve table\n";return !f.eof();}
