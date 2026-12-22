#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U=uint16_t;
U L[16][65536];
U mul(U a,U b){
 return L[a&15][b]|(L[(a>>4)&15][b]<<4)|(L[(a>>8)&15][b]<<8)|(L[(a>>12)&15][b]<<12);
}
U p[48][48][48];
bool tr(U a){return popcount(unsigned(a&0x8421))%2;}
int main(){
 for(int a=1;a<16;a++)for(int b=0;b<65536;b++)for(int k=0;k<4;k++)if((a>>k)&1)L[a][b]^=(b>>(4*k))&15;
 U A[3][48];
 for(int i=0;i<48;i++)for(int k=0;k<3;k++)cin>>A[k][i];
 for(int i=0;i<48;i++)for(int j=0;j<48;j++)for(int k=0;k<48;k++)p[i][j][k]=mul(mul(A[0][i],A[1][j]),A[2][k]);
 mt19937 R(454);
 for(int nc=1;nc<=5;nc++)for(int ne=nc;ne<=nc+1;ne++){
  int n=nc+ne;vector<int>a(n),b(n),c(n),d(n);
  bool found=false;
  for(int z=0;z<2000000&&!found;z++){
   for(int i=0;i<nc;i++)a[i]=32+(R()%16);
   for(int i=nc;i<n;i++)a[i]=R()%32;
   b=a;c=a;for(int i=0;i<n;i++)d[i]=i;
   shuffle(b.begin(),b.end(),R);shuffle(c.begin(),c.end(),R);shuffle(d.begin(),d.end(),R);
   unsigned seen=0;bool ok=true;
   for(int i=0;i<n&&ok;i++)if(!(seen>>i&1)){
    U v=0x8421;int j=i;
    do{
     seen|=1u<<j;
     v=mul(v,p[a[j]][b[j]][c[j]]);
     j=d[j];
    }while(j!=i&&v);
    ok=tr(v);
   }
   if(!ok)continue;
   found=true;cout<<"witness "<<nc<<" core "<<ne<<" exterior after "<<z<<" trials\n";
   for(auto&a0:{a,b,c,d}){for(int j:a0)cout<<j<<" ";cout<<"\n";}
   cout.flush();
  }
  if(!found)cout<<"none "<<nc<<" "<<ne<<endl;
 }
}
