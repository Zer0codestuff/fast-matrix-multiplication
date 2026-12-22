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
int main(int argc,char**argv){
 if(argc!=3){cerr<<"usage: census tensor.txt output-directory\n";return 2;}
 ifstream in(argv[1]);for(int a=0;a<8;a++)for(int x=0;x<8;x++){int r;if(!(in>>r)||r<0||r>255)return 2;TT[0][a][x]=r;}
 int trailing;if(in>>trailing || !in.eof())return 2;
 for(int i=0;i<8;i++)for(int j=0;j<8;j++)for(int k=0;k<8;k++) if((TT[0][i][j]>>k)&1){
  TT[1][j][k]|=1<<i;TT[2][k][i]|=1<<j;}
 for(int a=0;a<3;a++)for(int d:{3,5}){
 int p=(d-1)/2;vector<int>L,H;array<int,32>idx{};
 for(int x=0;x<(1<<d);x++){
  if(__builtin_popcount(x)==p){idx[x]=L.size();L.push_back(x);}
  if(__builtin_popcount(x)==p+1)H.push_back(x);
 }
 array<array<R,8>,256>S{};
 for(int x=1;x<256;x++){int h=__builtin_ctz(x),y=x^(1<<h);for(int j=0;j<8;j++)S[x][j]=S[y][j]^TT[a][h][j];}
 int cap=(d+7)*(d==3?2:6);
 map<int,int> counts; long id=0;vector<vector<int>> eligible,tight;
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
   if(r<=cap){eligible.push_back(b);if(r>cap-(d==3?2:6))tight.push_back(b);}
  }
 }
 if(id!=97155)return 2;
 cerr<<"a="<<a<<" d="<<d<<" cap="<<cap<<" count="<<id<<" eligible="<<eligible.size()<<"\n";
 for(auto [r,c]:counts)cerr<<r<<":"<<c<<" "; cerr<<"\n";
 ofstream out(string(argv[2])+"/eligible_"+to_string(a)+"_"+to_string(d)+".txt");
 for(auto b:eligible){for(int i:b)out<<i<<" ";out<<"\n";}
 ofstream out2(string(argv[2])+"/tight_"+to_string(a)+"_"+to_string(d)+".txt");
 for(auto b:tight){for(int i:b)out2<<i<<" ";out2<<char(10);}
 if(!out||!out2)return 2;
 }
}

