// Independent exact breadth-first atom spans for every 2x2x2 over F2,F3,F4,F5.
// Comparison uses elementary 2x2 exhaustive pencil geometry, not KCF code.
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
int q,add_[5][5],mul_[5][5],neg_[5];
int add(int x,int y){return add_[x][y];}
int mul(int x,int y){return mul_[x][y];}
void field(int n){q=n;for(int i=0;i<q;i++)for(int j=0;j<q;j++){
 if(q!=4){add_[i][j]=(i+j)%q;mul_[i][j]=(i*j)%q;}
 else {add_[i][j]=i^j;int z=0;for(int k=0;k<2;k++)if(j>>k&1)z^=i<<k;if(z&4)z^=7;mul_[i][j]=z;}
 }for(int i=0;i<q;i++)for(int j=0;j<q;j++)if(!add(i,j))neg_[i]=j;}
using D=array<uint8_t,8>;
int enc(const D& d){int s=0;for(int j=7;j>=0;j--)s=s*q+d[j];return s;}
int rankmat(const int* a){if(add(mul(a[0],a[3]),neg_[mul(a[1],a[2])]))return 2;return a[0]||a[1]||a[2]||a[3];}
bool independent(array<int,4> a,array<int,4> b){for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(mul(a[i],b[j])!=mul(a[j],b[i]))return true;return false;}
int formula(const D& d){
 array<int,4>a,b,c,e;for(int i=0;i<4;i++){a[i]=d[i];b[i]=d[i+4];}
 if(!independent(a,b))return max(rankmat(a.data()),rankmat(b.data()));
 c={a[0],a[1],b[0],b[1]};e={a[2],a[3],b[2],b[3]};if(!independent(c,e))return 2;
 c={a[0],a[2],b[0],b[2]};e={a[1],a[3],b[1],b[3]};if(!independent(c,e))return 2;
 // concise regular: a singular 2x2 pencil of independent slices always has a shared factor.
 int sumd=2-rankmat(b.data());
 for(int x=0;x<q;x++){int z[4];for(int j=0;j<4;j++)z[j]=add(a[j],mul(x,b[j]));sumd+=2-rankmat(z);}
 // Two distinct split roots means rank2; otherwise one bad chain and rank3.
 assert(sumd<=2);return 2+(sumd!=2);
}
int main(){
 for(int n:{2,3,4,5}){
  field(n);int Z=1;for(int j=0;j<8;j++)Z*=q;
  vector<D> digs(Z);for(int z=0;z<Z;z++){int x=z;for(int i=0;i<8;i++){digs[z][i]=x%q;x/=q;}}
  vector<array<int,2>> p;for(int x=0;x<q;x++)p.push_back({1,x});p.push_back({0,1});
  vector<D> atoms;
  for(auto a:p)for(auto b:p)for(auto c:p)for(int k=1;k<q;k++){D d;for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int h=0;h<2;h++)d[4*i+2*j+h]=mul(k,mul(a[i],mul(b[j],c[h])));atoms.push_back(d);}
  vector<int8_t> dist(Z,-1);dist[0]=0;vector<int> layer{0};int seen=1;long long transitions=0;
  for(int r=1;!layer.empty()&&seen<Z;r++){
   vector<int> next;
   for(int z:layer){for(const auto& a:atoms){D d;for(int i=0;i<8;i++)d[i]=add(a[i],digs[z][i]);int k=enc(d);transitions++;if(dist[k]<0){dist[k]=r;next.push_back(k);seen++;}}
    if(seen==Z)break;
   }
   layer.swap(next);
  }
  assert(seen==Z);int counts[5]={};for(int z=0;z<Z;z++){assert(dist[z]==formula(digs[z]));counts[dist[z]]++;}
  cout<<"{\"q\":"<<q<<",\"tensors\":"<<Z<<",\"rank1_atoms\":"<<atoms.size()<<",\"transitions\":"<<transitions<<",\"ranks\":["<<counts[0]<<","<<counts[1]<<","<<counts[2]<<","<<counts[3]<<","<<counts[4]<<"]}"<<endl;
 }
}
