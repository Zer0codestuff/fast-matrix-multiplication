#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
#include <iostream>
#include <fstream>
using namespace std;
using K=uint32_t;
int C[49][9];
struct B{
 K W[16][4]{};
 static K w2(K x){return ((x&0x55555555U)<<1) ^ ((x&0xAAAAAAAAU)>>1) ^ (x&0xAAAAAAAAU);}
 int insert(K x){
   while(x){
     int i=__builtin_ctz(x)>>1;int v=(x>>(2*i))&3U;
     if(W[i][1]){x^=W[i][v];continue;}
     K y=w2(x),z=x^y;
     if(v==1){W[i][1]=x;W[i][2]=y;W[i][3]=z;}
     else if(v==2){W[i][1]=z;W[i][2]=x;W[i][3]=y;}
     else{W[i][1]=y;W[i][2]=z;W[i][3]=x;}
     assert((W[i][1]>>(2*i)&3)==1);
     return i;
   }
   return -1;
 }
 void erase(int i){W[i][1]=0;}
};
B S[4];
K W[3][48][4];
vector<unsigned char> flags;
std::vector<unsigned char> lower;
int axis=0,depth=8,cohort[8];
uint64_t good[3]={},circ[3]={};
void scan(int d,int j,int z,uint64_t m){
 for(int i=j;i<=48-(depth-d);i++){
   int u[4];int k=0;
   while(k<4){u[k]=S[k].insert(W[axis][i][k]);if(u[k]<0)break;++k;}
   cohort[d]=i;
   if(d+1==depth){
      if(k==4){++good[axis];}
      else{
       bool ok=true;
       for(int a=0;a<8;a++){
         int l=0,q=1;
         for(int t=0;t<8;t++)if(t!=a)l+=C[cohort[t]][q++];
         if(!(lower[l]>>axis&1)){ok=false;break;}
       }
       if(ok){cout<<axis<<" "<<(m|(1ULL<<i))<<char(10);++circ[axis];}
      }
   }else if(k==4)scan(d+1,i+1,z+C[i][d+1],m|(1ULL<<i));
   while(k){--k;S[k].erase(u[k]);}
 }
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 ifstream in(argv[1]);
 for(auto&a:W)for(auto&b:a)for(auto&x:b){in>>x;assert(x);}
 assert(in);
 for(int i=0;i<49;i++)for(int j=0;j<9;j++)C[i][j]=(j==0?1:(i==0?0:C[i-1][j]+C[i-1][j-1]));
 lower.resize(C[48][7]);
 ifstream low(argv[2],ios::binary);
 low.read(reinterpret_cast<char*>(lower.data()),lower.size());assert(low&&low.peek()==EOF);
 for(axis=0;axis<3;axis++){scan(0,0,0,0);cerr<<"axis "<<axis<<" direct "<<good[axis]<<" / "<<C[48][8]<<" with minimal size8 "<<circ[axis]<<endl;}
}
