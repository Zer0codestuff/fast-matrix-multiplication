// Search exactly all positive unequal row loads from a finite verified leaf menu.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;const int N=96,B=97,INF=1e9;
int R[B][B][B],T[B][B][B];struct Rec{int r=INF,a,s,b,L,total; vector<int> widths;};Rec *O=new Rec[B*B*B];
int main(int argc,char**argv){if(argc!=4)return 2;ifstream tr(argv[1]),lr(argv[2]);int m,s,p,v,id;while(tr>>m>>s>>p>>v>>id)T[m][s][p]=v;while(lr>>m>>s>>p>>v){array<int,3>t={m,s,p};do{auto &z=R[t[0]][t[1]][t[2]];if(!z||v<z)z=v;}while(next_permutation(t.begin(),t.end()));}
 for(s=1;s<=N;s++)for(int L=3;L<=12;L++)for(int b=1;(L-1)*b<=N;b++){
  const int c=(L-2)*b,p=(L-1)*b;vector<int> menu;for(int a=1;a<=N;a++)if(R[a][s][c])menu.push_back(a);if(menu.empty())continue;
  for(int M:menu){vector<vector<int>>C(L+1,vector<int>(2*N+1,INF)),prev=C;C[0][0]=0;for(int l=1;l<=L;l++)for(int x=1;x<=2*N;x++)for(int a:menu){if(a>M||a>x)break;int r=R[a][s][c]+C[l-1][x-a];if(r<C[l][x]){C[l][x]=r;prev[l][x]=a;}}
   for(int x=1;x<=2*N;x++)if(C[L][x]<INF){for(int y=(x+1)/2;y<=min({N,x-M,x-(x+L-2)/(L-1)});y++){
    array<int,3>q={y,s,p};sort(q.begin(),q.end());int r=C[L][x];if(r>=T[q[0]][q[1]][q[2]])continue;
    auto&z=O[(q[0]*B+q[1])*B+q[2]];if(r>=z.r)continue;z={r,y,s,b,L,x,{}};int g=x;for(int l=L;l>0;l--){int a=prev[l][g];z.widths.push_back(a);g-=a;}sort(z.widths.begin(),z.widths.end());}
   }
  }
 }
 ofstream out(argv[3]);out<<"a\tb\tc\tref\tfee\tm\ts\tb\tL\ttotal\twidths\n";int ct=0;for(int x=1;x<=N;x++)for(int y=x;y<=N;y++)for(int z=y;z<=N;z++){auto&q=O[(x*B+y)*B+z];if(q.r>=INF)continue;ct++;out<<x<<'\t'<<y<<'\t'<<z<<'\t'<<T[x][y][z]<<'\t'<<q.r<<'\t'<<q.a<<'\t'<<q.s<<'\t'<<q.b<<'\t'<<q.L<<'\t'<<q.total<<'\t';for(size_t k=0;k<q.widths.size();k++){if(k)out<<',';out<<q.widths[k];}out<<'\n';}cerr<<ct<<" verified-leaf certified targets\n";
}
