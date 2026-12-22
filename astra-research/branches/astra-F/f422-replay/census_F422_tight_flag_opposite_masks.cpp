#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=unsigned __int128;
using R=uint8_t;
using Sl=array<array<R,8>,8>;
array<Sl,3> TT;
int rankF(vector<U> rows, int d){
 U z[96]={};int r=0;
 for(U q:rows){
  while(q){int j;uint64_t a=q;
   if(a)j=__builtin_ctzll(a);else j=64+__builtin_ctzll(uint64_t(q>>64));
   if(z[j])q^=z[j];else{z[j]=q;r++;break;}}
  if(r==d)break;
 }return r;
}

vector<U> kernelF(const vector<U>&rows,int n){
 U z[96]={};vector<U>B;
 for(U q:rows){
  while(q){int j;uint64_t a=q;
   if(a)j=__builtin_ctzll(a);else j=64+__builtin_ctzll(uint64_t(q>>64));
   if(z[j])q^=z[j];else{z[j]=q;break;}}
 }
 for(int j=0;j<n;j++)if(!z[j]){
  U x=U(1)<<j;
  for(int k=n-1;k>=0;k--)if(z[k]){
   U v=x&z[k];
   if(__builtin_parityll(uint64_t(v)^uint64_t(v>>64)))x|=U(1)<<k;
  }
  B.push_back(x);
 }return B;
}
bool supportCovered(const vector<U> &ker,int blocks,int cap,const vector<R>&support){
 uint16_t slabs[96][8]={};
 for(size_t i=0;i<ker.size();i++)for(int j=0;j<blocks;j++){
  const R q=R(ker[i]>>(8*j));
  for(int a=0;a<8;a++)if((q>>a)&1)slabs[i][a]|=1<<j;
 }
 R Z[8]={};
 for(int g=1;g<256;g++){
  uint16_t b[16]={};int rk=0;
  for(size_t j=0;j<ker.size();j++){
   uint16_t q=0;for(int a=0;a<8;a++)if((g>>a)&1)q^=slabs[j][a];
   while(q){int k=__builtin_ctz(q);if(b[k])q^=b[k];else{b[k]=q;rk++;break;}}
   if(rk>cap)break;
  }
  if(rk<=cap){
   R q=g;while(q){int k=__builtin_ctz(q);if(Z[k])q^=Z[k];else{Z[k]=q;break;}}
  }
 }
 for(R q:support){
  while(q){int k=__builtin_ctz(q);if(!Z[k])return false;q^=Z[k];}
 }
 return true;
}
bool paired(const vector<U>&M,int blocks,int cap,const vector<int>&b,const array<array<R,8>,256>&S){
 vector<R> B,C;
 for(int u:b){
  for(int j=0;j<8;j++){
    C.push_back(S[u][j]);
    R v=0;for(int k=0;k<8;k++)if((S[u][k]>>j)&1)v|=1<<k;
    B.push_back(v);
  }
 }
 auto R=kernelF(M,8*blocks);
 if(!supportCovered(R,blocks,cap,C))return false;
 vector<U>MT(M.size(),0);
 for(int j=0;j<(int)M.size();j++){
  U q=M[j];while(q){
   uint64_t z=q;int t=z?__builtin_ctzll(z):64+__builtin_ctzll(uint64_t(q>>64));
   MT[t]|=U(1)<<j;q^=U(1)<<t;
  }
 }
 return supportCovered(kernelF(MT,8*blocks),blocks,cap,B);
}
constexpr int base=9,nR=4782969;
array<int,7> pow9={1,9,81,729,6561,59049,531441};
vector<uint8_t> code3(nR,255);
void fillcode(int left,int k,array<int,7>&w,int m){
 if(k==8){
  if(left)return;
  int p=0;for(int j=0;j<7;j++)p+=min(w[j],8)*pow9[j];
  code3[p]=min<int>(code3[p],m);return;
 }
 for(int j=0;j<=left;j++){
  fillcode(left-j,k+1,w,m);
  for(int z=1;z<8;z++)if(__builtin_parity(k&z))w[z-1]++;
 }
 for(int z=1;z<8;z++)if(__builtin_parity(k&z))w[z-1]-=left+1;
}
void makecode(){
 array<int,7>w={};
 for(int m=0;m<=16;m++)fillcode(m,1,w,m);
 for(int j=0;j<7;j++)for(int x=nR-1;x>=0;x--)
  if(x/pow9[j]%9<8)code3[x]=min(code3[x],code3[x+pow9[j]]);
}
int dim3limit(const vector<int>&b,const array<int,256>&rs){
 int p=0;
 for(int z=1;z<8;z++){
  int u=0;for(int j=0;j<3;j++)if(z>>j&1)u^=b[j];
  p+=rs[u]*pow9[z-1];
 }
 return code3[p];
}
array<array<array<uint8_t,256>,256>,2> im;
void makeimage(const array<array<R,8>,256>&S){
 for(int s=1;s<256;s++)for(int t=0;t<2;t++){
  vector<int>M;
  for(int j=0;j<8;j++){
   int u=0;
   if(t){for(int k=0;k<8;k++)if((S[s][k]>>j)&1)u|=1<<k;}
   else u=S[s][j];
   M.push_back(u);
  }
  vector<int>V={0};
  for(int u:M){int l=V.size();for(int i=0;i<l;i++)V.push_back(V[i]^u);}
  for(int u:V)im[t][s][u]=1;
 }
}
bool permit3(const vector<int>&b,const array<int,256>&rs,int budget,const array<array<R,8>,256>&S){
 array<int,7> U;int co=0;
 for(int z=1;z<8;z++){
  int u=0;for(int j=0;j<3;j++)if(z>>j&1)u^=b[j];
  U[z-1]=u;co+=rs[u]*pow9[z-1];
 }
 for(int t=0;t<2;t++){
  array<int,8>Z={};
  for(int y=1;y<256;y++){
   int p=co;
   for(int z=0;z<7;z++)if(im[t][U[z]][y])p-=pow9[z];
   if(code3[p]<budget){
    int u=y;while(u){int j=__builtin_ctz(u);if(Z[j])u^=Z[j];else{Z[j]=u;break;}}
   }
  }
  for(int s:b)for(int j=0;j<8;j++){
   int u=0;
   if(t){for(int k=0;k<8;k++)if((S[s][k]>>j)&1)u|=1<<k;}
   else u=S[s][j];
   while(u){int k=__builtin_ctz(u);if(!Z[k])return false;u^=Z[k];}
  }
 }
 return true;
}
const int ns=96;
array<uint64_t,4> allowMask(const vector<U>&ker,int blocks,int cap,int t,int d,int m,const vector<int>&b,const array<int,256>& rs){
 uint16_t slabs[ns][8]={};
 for(size_t i=0;i<ker.size();i++)for(int j=0;j<blocks;j++){
  const R q=R(ker[i]>>(8*j));
  for(int a=0;a<8;a++)if((q>>a)&1)slabs[i][a]|=1<<j;
 }
 array<int,7> V{};int co=0;
 if(d==3)for(int z=1;z<8;z++){
  for(int i=0;i<3;i++)if(z>>i&1)V[z-1]^=b[i];
  co+=rs[V[z-1]]*pow9[z-1];
 }
 array<uint64_t,4> mask={};
 for(int g=1;g<256;g++){
  if(d==3){int p=co;for(int z=0;z<7;z++)if(im[t][V[z]][g])p-=pow9[z];if(code3[p]>=m)continue;}
  uint16_t b[16]={};int rk=0;
  for(size_t j=0;j<ker.size();j++){
   uint16_t q=0;for(int a=0;a<8;a++)if((g>>a)&1)q^=slabs[j][a];
   while(q){int k=__builtin_ctz(q);if(b[k])q^=b[k];else{b[k]=q;rk++;break;}}
   if(rk>cap)break;
  }
  if(rk<=cap)mask[g/64]|=1ull<<(g%64);
 }
 return mask;
}
int main(int argc,char**argv){
 makecode();
 ifstream in(argv[1]);for(int a=0;a<8;a++)for(int x=0;x<8;x++){int r;in>>r;TT[0][a][x]=r;}
 for(int i=0;i<8;i++)for(int j=0;j<8;j++)for(int k=0;k<8;k++) if((TT[0][i][j]>>k)&1){
  TT[1][j][k]|=1<<i;TT[2][k][i]|=1<<j;}
 for(int a=0;a<1;a++)for(int d:{3,5}){
 int p=(d-1)/2;vector<int>L,H;array<int,32>idx{};
 for(int x=0;x<(1<<d);x++){
  if(__builtin_popcount(x)==p){idx[x]=L.size();L.push_back(x);}
  if(__builtin_popcount(x)==p+1)H.push_back(x);
 }
 array<array<R,8>,256>S{};
 for(int x=1;x<256;x++){int h=__builtin_ctz(x),y=x^(1<<h);for(int j=0;j<8;j++)S[x][j]=S[y][j]^TT[a][h][j];}
 int cap=(d+8)*(d==3?2:6);
 array<int,256>rs={};
 for(int x=1;x<256;x++){vector<U> v(S[x].begin(),S[x].end());rs[x]=rankF(v,8);}
 makeimage(S);
 map<int,int> codeGain,cutGain;map<int,int> counts; long id=0;long single=0;vector<vector<int>> eligible,tight;
 string dir=argv[2];
 ifstream caps(dir+"/"+(d==3?"cap":"recursive")+"_axis0_d"+to_string(d)+".txt");
 ofstream maskfile(dir+"/opposite_masks_d"+to_string(d)+".txt");
 vector<int>b(d); vector<U>rows; rows.reserve(8*H.size());
 for(int piv=0;piv<256;piv++)if(__builtin_popcount(piv)==d){
  vector<pair<int,int>> slots;int k=0;
  for(int j=0;j<8;j++)if(piv>>j&1){b[k]=1<<j;for(int l=j+1;l<8;l++)if(!(piv>>l&1))slots.push_back({k,l});k++;}
  for(int x=0;x<(1<<slots.size());x++){
   if(x){auto [i,j]=slots[__builtin_ctz(x)];b[i]^=1<<j;}
   rows.clear();
   for(int t:H)for(int j=0;j<8;j++){
    U z=0;for(int k=0;k<d;k++)if(t>>k&1)z|=(U(S[b[k]][j])<<(8*idx[t^(1<<k)]));
    rows.push_back(z);
   }
   int r=rankF(rows,8*L.size());counts[r]++;id++;
   int step=d==3?2:6;
   int c;
   if(!(caps>>c))return 2;
   for(int u:b){int h;if(!(caps>>h)||h!=u)return 2;}
   if(c==8-d){
    int m=16-c,threshold=(m-1)*step+int(L.size())-r;
    vector<U>MT(rows.size(),0);
    for(int j=0;j<(int)rows.size();j++){
     U q=rows[j];while(q){
      uint64_t z=q;int t=z?__builtin_ctzll(z):64+__builtin_ctzll(uint64_t(q>>64));
      MT[t]|=U(1)<<j;q^=U(1)<<t;
     }
    }
    auto B=allowMask(kernelF(MT,8*L.size()),L.size(),threshold,1,d,m,b,rs);
    auto C=allowMask(kernelF(rows,8*L.size()),L.size(),threshold,0,d,m,b,rs);
    int nb=0,nc=0;for(int h=0;h<4;h++){nb+=__builtin_popcountll(B[h]);nc+=__builtin_popcountll(C[h]);}
    if(nb<255||nc<255){
     for(int u:b)maskfile<<u<<" ";
     for(auto u:B)maskfile<<u<<" ";
     for(auto u:C)maskfile<<u<<" ";
     maskfile<<"\n";
    }
   }
  }
 }
 cerr<<"done d="<<d<<" count "<<id<<endl;
 }
}
