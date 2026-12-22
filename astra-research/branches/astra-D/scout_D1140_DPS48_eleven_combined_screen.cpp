// Positive characteristic certificates for all D1134 eleven-distinct misses.
#include <fstream>
#include <iostream>
#include <cassert>
#include <array>
#include <algorithm>
#include <string>
#include <stdint.h>
using namespace std;
using K=uint64_t;
struct Mod{
 int p,iv[256],mul[256][256];
 Mod(int q){p=q;for(int a=0;a<q;a++)for(int b=0;b<q;b++){mul[a][b]=a*b%q;if(a*b%q==1)iv[a]=b;}}
};
Mod M0(13),M1(109);
int X[2][3][4][48][16];
struct El{
 int p,rank=0;
 int v[16][16]{};
 Mod* m;
 El(Mod* q):p(q->p),m(q){}
 int piv(int* w){
   for(int j=0;j<16;j++)if(w[j]){
     if(!v[j][j])return j;
     int a=p-w[j];for(int k=j;k<16;k++){int z=w[k]+m->mul[a][v[j][k]];w[k]=z>=p?z-p:z;}
   }
   return -1;
 }
 void add(int j,int* w){assert(j>=0&&!v[j][j]);int a=m->iv[w[j]];for(int z=j;z<16;z++)v[j][z]=m->mul[a][w[z]];rank++;}
};
int K0[11];
int greedy(int p,int a,int shift,bool rev){
 auto pp=p?&M1:&M0;
 array<El,4> g{El(pp),El(pp),El(pp),El(pp)};
 for(int h=0;h<11;h++){
  int j=K0[(h*(rev?10:1)+shift)%11],W[4][16],q[4];
  for(int s=0;s<4;s++){for(int k=0;k<16;k++)W[s][k]=X[p][a][s][j][k];q[s]=g[s].piv(W[s]);if(q[s]<0)goto NEXT;}
  for(int s=0;s<4;s++)g[s].add(q[s],W[s]);
 NEXT:;
 }
 return g[0].rank;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 ifstream h(argv[1]);for(int p=0;p<2;p++)for(int a=0;a<3;a++)for(int s=0;s<4;s++)for(int j=0;j<48;j++)for(int k=0;k<16;k++)assert(h>>X[p][a][s][j][k]);
 ifstream z(argv[2]);K crit[24];for(auto& x:crit)assert(z>>x);
 ifstream f(argv[3]);K a;int pass=0,cnt=0,add=0,more=0;
 while(f>>a){
   int v=0;for(K b=a;b;b&=b-1)K0[v++]=__builtin_ctzll(b);assert(v==11);cnt++;
   if(any_of(crit,crit+24,[a](K z){return (a&z)==z;})){pass++;add++;continue;}
   int best[3]{};int total=0;
   for(int p=0;p<2;p++){for(int t=0;t<3;t++){for(int h=0;h<3;h++)best[h]=max(best[h],greedy(p,h,0,t%2));for(int h=0;h<3;h++)if(t)best[h]=max(best[h],greedy(p,h,t*3,t%2));total=best[0]+best[1]+best[2];if(total>=24)goto OK;}}
 OK:
   if(total>=24){pass++;}else{more++;cout<<a<<" "<<best[0]<<" "<<best[1]<<" "<<best[2]<<'\n';}
 }
 assert(cnt==pass+more);
 cerr<<"tested "<<cnt<<" pass "<<pass<<" by critical-ten-monotonicity "<<add<<" fallback "<<more<<endl;
}
