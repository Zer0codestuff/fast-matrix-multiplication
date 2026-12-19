// General k-out-of-L row-dependent decoding bounds and exact [3,2] integer parity special case.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;constexpr int MX=97;int R[MX][MX][MX];struct W{int cost=1000000000,m,s,r,k;};W Q[MX][MX][MX],P[MX][MX][MX];
int main(int argc,char**argv){if(argc!=4)return 2;int N=stoi(argv[1]);ifstream f(argv[2]);int m,s,p,v,id;while(f>>m>>s>>p>>v>>id){if(p>N)continue;array<int,3>a={m,s,p};do{R[a[0]][a[1]][a[2]]=v;}while(next_permutation(a.begin(),a.end()));}
for(s=1;s<=N;s++)for(int r=1;r*2<=N;r++){
 int K=N/r,L=K*N;vector<int>d(L+1,1000000000);d[0]=0;
 for(m=1;m<=N;m++){int price=R[m][s][r];for(int i=m;i<=L;i++)d[i]=min(d[i],d[i-m]+price);
  for(int k=2;k<=K;k++){int p=k*r;array<int,3>t={m,s,p};sort(t.begin(),t.end());auto &z=Q[t[0]][t[1]][t[2]];if(d[k*m]<z.cost)z={d[k*m],m,s,r,k};}
  if(2*r<=N){array<int,3>t={m,s,2*r};sort(t.begin(),t.end());auto&z=P[t[0]][t[1]][t[2]];for(int a=1;a<m;a++)for(int b=a;b<=m-a-1;b++){int c=m-a-b,pr=R[m-a][s][r]+R[m-b][s][r]+R[m-c][s][r];if(pr<z.cost)z={pr,m,s,r,2};}}
 }}
ofstream o(argv[3]);o<<"a\tb\tc\tmatched\tfee\tm\ts\tr\tk\tkind\n";int qs=0,ps=0;for(m=1;m<=N;m++)for(s=m;s<=N;s++)for(p=s;p<=N;p++){for(int k=0;k<2;k++){auto&z=k?P[m][s][p]:Q[m][s][p];if(z.cost>=R[m][s][p])continue;if(k)ps++;else qs++;o<<m<<'\t'<<s<<'\t'<<p<<'\t'<<R[m][s][p]<<'\t'<<z.cost<<'\t'<<z.m<<'\t'<<z.s<<'\t'<<z.r<<'\t'<<z.k<<'\t'<<(k?"three":"all")<<'\n';}}cerr<<qs<<" coded, "<<ps<<" three-job parity gains\n";}
