#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <set>
#include <algorithm>
using namespace std;

int rankbits(vector<unsigned> X){
 unsigned p[32]={};int r=0;
 for(unsigned row:X){
   while(row){
     int i=31-__builtin_clz(row);
     if(!p[i]){p[i]=row;r++;break;}
     row^=p[i];
   }
 }
 return r;
}
using Arr=array<int,4>;
int dot2(int x,int y){return __builtin_parity(x&y);}
int prod(int A,int B){
 int C=0;
 for(int i=0;i<2;i++) for(int j=0;j<2;j++)
   C|=(__builtin_parity(((A>>(2*i))&3)&(((B>>j)&1)|(((B>>(j+2))&1)<<1))))<<(2*i+j);
 return C;
}
bool inv(int a){return (((a&1)*((a>>3)&1))^(((a>>1)&1)*((a>>2)&1)))!=0;}
array<int,4> amplify(int a){
 Arr o{};
 for(int u=0;u<2;u++)for(int v=0;v<2;v++) if((a>>(u*2+v))&1)
  for(int j=0;j<2;j++)o[u*2+j]|=1<<(v*2+j);
 return o;
}
int main(){
 vector<int> gl;for(int a=1;a<16;a++)if(inv(a))gl.push_back(a);
 vector<Arr> orbs;
 set<Arr> seen;
 for(int a=1;a<16;a++)for(int b=1;b<16;b++) if(b!=a)
  for(int c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))
   for(int d=1;d<16;d++)if(d!=a&&d!=b&&d!=c&&d!=(a^b)&&d!=(a^c)&&d!=(b^c)&&d!=(a^b^c)){
    Arr x={a,b,c,d}; if(seen.count(x))continue; orbs.push_back(x);
    for(int u:gl)for(int v:gl){
      Arr y{};for(int i=0;i<4;i++)y[i]=prod(prod(u,x[i]),v);
      seen.insert(y);
    }
   }
 fprintf(stderr,"ORBS %zu %zu\n",orbs.size(),seen.size());
 for(int unknown:{1,2,3}){
  uint64_t stats[13]={},tests=0,good=0,witness=0;
  for(Arr x:orbs){
   Arr A[5];int z=0;
   for(int i=0;i<5;i++)if(i!=unknown)A[i]=amplify(x[z++]);
   unsigned base[12]={};
   for(int i=0;i<3;i++)for(int k=0;k<4;k++)
      for(int j=0;j<3;j++)if(i+j!=unknown)base[4*i+k]|=A[i+j][k]<<(4*j);
   for(unsigned q=0;q<65536;q++){
    tests++;
    vector<unsigned> rows(base,base+12);
    for(int i=0;i<3;i++){
     int j=unknown-i;if(j<0||j>=3)continue;
     for(int k=0;k<4;k++)rows[4*i+k]|=((q>>(4*k))&15)<<(4*j);
    }
    int r=rankbits(rows);stats[r]++;
    if(r>7)continue;good++;
    vector<unsigned> top, horizontal;
    for(int i=0;i<8;i++){top.push_back(rows[i]);horizontal.push_back(rows[i]|(rows[i+4]<<12));}
    if(rankbits(top)!=rankbits(horizontal))continue;
    vector<unsigned> left, vertical;
    for(auto u:rows)left.push_back(u&255);
    vertical=left;
    for(auto u:rows)vertical.push_back(u>>4);
    if(rankbits(left)!=rankbits(vertical))continue;
    if(witness++==0){printf("FIRST %d basis %d,%d,%d,%d unknown %u rank %d\n",unknown,x[0],x[1],x[2],x[3],q,r);fflush(stdout);}
   }
  }
  printf("DONE omit %d tests %llu rank<=7 %llu exact-realization %llu\n",unknown,(unsigned long long)tests,(unsigned long long)good,(unsigned long long)witness);
  for(int i=0;i<13;i++)if(stats[i])printf(" %d:%llu",i,(unsigned long long)stats[i]); puts("");fflush(stdout);
 }
}
