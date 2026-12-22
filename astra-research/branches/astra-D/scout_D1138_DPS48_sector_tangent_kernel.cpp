// Exact F4 tangent-capacity blocks for the native physical-plane arrangement.
#include <iostream>
#include <vector>
#include <array>
#include <fstream>
#include <cstdint>
#include <cassert>
#include <algorithm>
using namespace std;
using K=uint64_t;
constexpr int L=128,COLS=4096,R=48*46;
using W=array<K,L>;
using Q=array<K,(R+31)/32>;
uint32_t V[3][48][4];
int pr[3][48][4];
inline K tw(K x){return ((x&0x5555555555555555ULL)<<1)^((x&0xaaaaaaaaaaaaaaaaULL)>>1)^(x&0xaaaaaaaaaaaaaaaaULL);}
int m[4][4];
int main(int argc,char**argv){
 if(argc<2||argc>4)return 2;
 ifstream in(argv[1]);
 for(int a=0;a<3;a++)for(int h=0;h<48;h++)for(int s=0;s<4;s++){assert(in>>V[a][h][s]);assert(V[a][h][s]);pr[a][h][s]=__builtin_ctz(V[a][h][s])/2;}
 for(int j=0;j<4;j++)m[1][j]=j,m[2][j]=tw(j),m[3][j]=j^tw(j);
 for(int ss=argc>=3?atoi(argv[2]):0;ss<(argc>=4?atoi(argv[3]):64);ss++){
  int s[3]={ss/16,ss/4%4,ss%4};
  vector<array<W,3>> B(COLS);
  vector<int> Y(COLS);
  vector<array<Q,3>> lifts(COLS);
  vector<Q> Rel;
  int rank=0,rc=0,nans=0;
  vector<int> rowdesc;
  for(int h=0;h<48;h++)for(int a=0;a<3;a++)for(int j=0;j<16;j++){
   if(a>0&&j==pr[a][h][s[a]])continue;
   W q{};
   for(int i=0;i<16;i++)for(int k=0;k<16;k++){
    int t[3];t[a]=j;t[(a+1)%3]=i;t[(a+2)%3]=k;
    int p=m[(V[(a+1)%3][h][s[(a+1)%3]]>>(2*i))&3][(V[(a+2)%3][h][s[(a+2)%3]]>>(2*k))&3];
    int e=256*t[0]+16*t[1]+t[2];q[e/32]|=K(p)<<(2*(e%32));
   }
   Q v{};v[rc/32]|=K(1)<<(2*(rc%32));rc++;bool f=false;
   for(int i=0;i<L&&!f;i++)while(q[i]){
     int j=__builtin_ctzll(q[i])/2,p=32*i+j,t=(q[i]>>(2*j))&3;
     if(!Y[p]){
       Y[p]=rc;rank++;
       W z,w;for(int u=i;u<L;u++){z[u]=tw(q[u]);w[u]=q[u]^z[u];}
       for(int u=i;u<L;u++){B[p][0][u]=(t==1?q[u]:t==2?w[u]:z[u]);B[p][1][u]=(t==1?z[u]:t==2?q[u]:w[u]);B[p][2][u]=(t==1?w[u]:t==2?z[u]:q[u]);}
       for(int u=0;u<int(v.size());u++){
         K x=v[u],z=tw(x),w=x^z;
         lifts[p][0][u]=(t==1?x:t==2?w:z);
         lifts[p][1][u]=(t==1?z:t==2?x:w);
         lifts[p][2][u]=(t==1?w:t==2?z:x);
       }
       f=true;break;
     }else{
       auto b=B[p][t-1].data();for(int u=i;u<L;u++)q[u]^=b[u];auto g=lifts[p][t-1].data();for(int u=0;u<int(v.size());u++)v[u]^=g[u];
     }
   }
   if(!f){nans++;rowdesc.push_back(rc-1);Rel.push_back(v);}
  }
  assert(rc==R);assert(rank+nans==R);
  cout<<ss<<" "<<rank<<" "<<nans<<'\n';
  for(auto& q:Rel){for(auto x:q) cout<<x<<" ";cout<<'\n';}
 }
}
