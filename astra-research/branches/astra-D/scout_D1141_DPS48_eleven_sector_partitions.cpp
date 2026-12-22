#include <fstream>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
using K=uint64_t;
using I=uint32_t;
I V[3][48][4];
I tw(I x){return ((x&0x55555555)<<1)^((x&0xaaaaaaaa)>>1)^(x&0xaaaaaaaa);}
int N=11,S=1<<11;
int R[4][1<<11],D[4][1<<11],K0[11];
struct E{
 I b[16][4]{};
 int r=0;
 void put(I x){while(x){int j=__builtin_ctz(x)/2,a=x>>(2*j)&3;
  if(b[j][a])x^=b[j][a];
  else{I d=tw(x),e=x^d;
    b[j][1]=a==1?x:a==2?e:d;
    b[j][2]=a==1?d:a==2?x:e;
    b[j][3]=a==1?e:a==2?d:x;++r;return;
  }}
 }
};
void read_R(int a,int s,int i,int mask,E B){
 if(i==N){R[s][mask]=B.r;return;}
 read_R(a,s,i+1,mask,B);
 B.put(V[a][K0[i]][s]);read_R(a,s,i+1,mask|1<<i,B);
}
int part[4];
void replay(int s,int x){
 if(s==0){part[0]=x;cout<<" "<<part[0]<<","<<part[1]<<","<<part[2]<<","<<part[3];return;}
 for(int c=x;;c=(c-1)&x){
  if(D[s][x]==D[s-1][x^c]+R[s][c]){part[s]=c;replay(s-1,x^c);}
  if(!c)break;
 }
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 ifstream h(argv[1]);for(int a=0;a<3;a++)for(auto& x:V[a])for(auto& q:x)assert(h>>q);
 ifstream f(argv[2]);K m;int t[3];
 while(f>>m>>t[0]>>t[1]>>t[2]){
  int a=min_element(t,t+3)-t;assert(t[a]==7);
  int v=0;for(K b=m;b;b&=b-1)K0[v++]=__builtin_ctzll(b);assert(v==N);
  for(int s=0;s<4;s++)read_R(a,s,0,0,E{});
  for(int x=0;x<S;x++)D[0][x]=R[0][x];
  for(int s=1;s<4;s++)for(int x=0;x<S;x++){
   int q=N;
   for(int c=x;;c=(c-1)&x){q=min(q,D[s-1][x^c]+R[s][c]);if(!c)break;}
   D[s][x]=q;
  }
  cout<<m<<" "<<a<<" "<<D[3][S-1];
  if(D[3][S-1]==7)replay(3,S-1);
  cout<<'\n';
 }
}
