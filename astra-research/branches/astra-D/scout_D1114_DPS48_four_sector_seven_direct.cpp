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
int axis=0,depth=7;
uint64_t good[3]={};
void scan(int d,int j,int z){
 for(int i=j;i<=48-(depth-d);i++){
   int u[4];int k=0;
   while(k<4){u[k]=S[k].insert(W[axis][i][k]);if(u[k]<0)break;++k;}
   if(k==4){
      int t=z+C[i][d+1];
      if(d+1==depth){flags[t]|=1<<axis;++good[axis];}
      else scan(d+1,i+1,t);
   }
   while(k){--k;S[k].erase(u[k]);}
 }
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 depth=atoi(argv[1]);assert(depth==6||depth==7||depth==8);
 ifstream in(argv[2]);
 for(auto&a:W)for(auto&b:a)for(auto&x:b){in>>x;assert(x);}
 assert(in);
 for(int i=0;i<49;i++)for(int j=0;j<9;j++)C[i][j]=(j==0?1:(i==0?0:C[i-1][j]+C[i-1][j-1]));
 flags.resize(C[48][depth]);
 for(axis=0;axis<3;axis++){scan(0,0,0);cerr<<"axis "<<axis<<" direct "<<good[axis]<<" / "<<flags.size()<<endl;}
 ofstream out(argv[3],ios::binary);
 out.write(reinterpret_cast<char*>(flags.data()),flags.size());
 assert(out);
}
