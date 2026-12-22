#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using K=uint64_t;
K key(vector<int>b){
 int R[8]={};
 for(int x:b)while(x){int i=__builtin_ctz(x);
  if(R[i])x^=R[i];else{
   for(int j=i+1;j<8;j++)if((x>>j&1)&&R[j])x^=R[j];
   for(int j=0;j<i;j++)if(R[j]>>i&1)R[j]^=x;
   R[i]=x;break;
  }
 }
 K q=0;for(int a=0;a<8;a++)q|=K(R[a])<<(8*a);
 return q;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 string dir=argv[1];
 unordered_map<K,int> lower[9];
 for(int d:{3,5}){
  ifstream f(dir+"/cap_axis0_d"+to_string(d)+".txt");
  vector<int>b(d);int c;
  while(f>>c){
   for(int&i:b)f>>i;
   if(!lower[d].emplace(key(b),16-c).second)return 2;
  }
  if(lower[d].size()!=97155)return 2;
 }
 int T[8][8];ifstream tf(argv[2]);for(auto&R:T)for(int&q:R)tf>>q;assert(tf);
 int rs[256]={};
 for(int g=1;g<256;g++){
  int M[8]={};
  for(int j=0;j<8;j++)if(g>>j&1)for(int k=0;k<8;k++)M[k]^=T[j][k];
  K Q=key(vector<int>(M,M+8));for(int j=0;j<8;j++)rs[g]+=((Q>>(8*j))&255)!=0;
 }
 for(int d=4;d<=7;d++){
  int maxName=(1<<d);
  vector<int>ID(256);map<int,int> hist;
  vector<vector<int>> hab;
  for(int z=1;z<maxName;z++){
   int h=__builtin_ctz(z);
   vector<int> a;
   for(int j=h+1;j<d;j++)a.push_back((1<<j)^((z>>j&1)?1<<h:0));
   for(int j=0;j<h;j++)a.push_back(1<<j);
   hab.push_back(a);
  }
  vector<int>b(d);
  ofstream out(dir+"/affine_axis0_d"+to_string(d)+".txt");
  for(int piv=0;piv<256;piv++)if(__builtin_popcount(piv)==d){
   vector<pair<int,int>> slots;int k=0;
   for(int j=0;j<8;j++)if(piv>>j&1){b[k]=1<<j;for(int l=j+1;l<8;l++)if(!(piv>>l&1))slots.push_back({k,l});k++;}
   for(int x=0;x<(1<<slots.size());x++){
    if(x){auto [i,j]=slots[__builtin_ctz(x)];b[i]^=1<<j;}
    for(int i=1;i<maxName;i++){int c=i&-i;ID[i]=ID[i^c]^b[__builtin_ctz(c)];}
    int rr=0, ss=0, cs[128]={},bc[128]={};
    for(int h=1;h<maxName;h++){
     const auto&A=hab[h-1];
     vector<int>v;
     for(int i:A)v.push_back(ID[i]);
     int r=lower[d-1].at(key(v));ss+=r;rr=max(rr,r);bc[h]=r;
     int sum=0;for(int z=1;z<maxName;z++)if(__builtin_parity(h&z))sum+=rs[ID[z]];
     int den=maxName/4;cs[h]=(sum+den-1)/den;
    }
    const int div=maxName-2;
    rr=max(rr,(ss+div-1)/div);
    K B=key(b);
    if(auto it=lower[d].find(B);it!=lower[d].end())rr=max(rr,it->second);
    for(;rr<=16;rr++){
     int nd=0;bool ok=true;
     for(int h=1;h<maxName;h++){
      int atLeast=max(0,cs[h]-rr);
      if(atLeast>rr-bc[h]){ok=false;break;}
      nd+=atLeast;
     }
     if(ok&&nd<=rr)break;
    }
    lower[d][B]=rr;
    out<<16-rr;for(int r:b)out<<" "<<r;out<<"\n";
    hist[rr]++;
   }
  }
  cout<<"d "<<d<<" n "<<lower[d].size()<<" histogram";
  for(auto[r,n]:hist)cout<<" "<<r<<":"<<n;
  cout<<endl;
 }
}
