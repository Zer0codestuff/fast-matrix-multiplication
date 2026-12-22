#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
using namespace std;
using P=array<uint64_t,4>;
int T[8][8][8];
array<P,256> ann;
void intersect(P&a,const P&b){for(int i=0;i<4;i++)a[i]&=b[i];}
void enumerate(int k, int &best,int &n,vector<int>&w){
 for(int s=0;s<256;s++)if(popcount(unsigned(s))==k){
  vector<int>R;vector<pair<int,int>>J;
  for(int i=0;i<8;i++)if(s>>i&1){
   for(int j=i+1;j<8;j++)if(!(s>>j&1))J.emplace_back(R.size(),j);
   R.push_back(1<<i);
  }
  for(unsigned z=0;z<(1u<<J.size());z++){
   auto V=R;
   for(int j=0;j<int(J.size());j++)if(z>>j&1)V[J[j].first]|=1<<J[j].second;
   P W;W.fill(~uint64_t(0));
   for(int u:V)intersect(W,ann[u]);
   int t=0;for(auto u:W)t+=popcount(u);
   assert(t>=1&&popcount(unsigned(t))==1);
   int d=bit_width(unsigned(t))-1;
   if(d>best){best=d;w=V;}n++;
  }
 }
}
int main(){
 int N[9]={1,255,10795,97155,200787,97155,10795,255,1};
 for(int i=0;i<8;i++)for(int j=0;j<8;j++){int u;cin>>u;assert(0<=u&&u<256);for(int k=0;k<8;k++)T[i][j][k]=(u>>k)&1;}
 int F[3][3][9]{};
 for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){
  int c=3-a-b;
  for(int x=0;x<256;x++){
   P W{};
   for(int y=0;y<256;y++){
    bool z=false;
    for(int k=0;k<8;k++){
     int r=0,v[3]={};v[c]=k;
     for(int i=0;i<8;i++)if(x>>i&1)for(int j=0;j<8;j++)if(y>>j&1){v[a]=i;v[b]=j;r^=T[v[0]][v[1]][v[2]];}
     z|=r!=0;if(z)break;
    }
    if(!z)W[y/64]|=uint64_t(1)<<(y%64);
   }
   ann[x]=W;
  }
  for(int k=0;k<=8;k++){
   int u=-1,n=0;vector<int>W;
   enumerate(k,u,n,W);assert(n==N[k]);F[a][b][k]=u;
   cout<<"pair "<<a<<" "<<b<<" k "<<k<<" max dual dimension "<<u<<" flags "<<n<<" witness";
   for(int z:W)cout<<" "<<z;
   cout<<"\n";
  }
 }
 int best=27;
 for(int a=0;a<=8;a++)for(int b=0;b<=8;b++)for(int c=0;c<=8;c++)if(b<=F[0][1][a]&&c<=F[0][2][a]&&c<=F[1][2][b])
  best=min(best,24-a-b-c);
 cout<<"relaxed minimum sum head dimensions "<<best<<endl;
 for(int a=0;a<=8;a++)for(int b=0;b<=8;b++)for(int c=0;c<=8;c++)if(b<=F[0][1][a]&&c<=F[0][2][a]&&c<=F[1][2][b]&&24-a-b-c==best)
  cout<<8-a<<" "<<8-b<<" "<<8-c<<"\n";
}
