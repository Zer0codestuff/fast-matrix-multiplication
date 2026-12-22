#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cstdint>
using namespace std;
constexpr int mod=251,n=48,D=64;
array<int,mod> inv;
using Row=array<int,D>;
using Space=array<Row,D>;
struct Span{
 Space a;
 array<int,D> ix{};
 int rank=0;
 bool add(Row r){
   for(int j=0;j<D;j++){
     if(!r[j]) continue;
     if(!ix[j]){
       int h=inv[r[j]]; for(int k=j;k<D;k++)r[k]=r[k]*h%mod;
       a[j]=r;ix[j]=1;++rank;return true;
     }
     int h=r[j];r[j]=0;for(int k=j+1;k<D;k++)r[k]=(r[k]+mod*mod-h*a[j][k])%mod;
   }return false;
 }
 void copy_from(const Span& S){
  ix=S.ix;rank=S.rank;for(int j=0;j<D;j++)if(ix[j])a[j]=S.a[j];
 }
};
int maxdepth=6,axis=0;
array<array<Row,4>,n> G;
array<Span,7> work;
void rec(uint64_t I,int d,int j,bool oldbad){
 if(d==maxdepth)return;
 for(int k=j;k<n;k++){
   uint64_t J=I|(1ULL<<k);
   bool bad=oldbad;
   if(!oldbad){
     auto& s=work[d+1];
     s.copy_from(work[d]);
     for(auto& row:G[k])s.add(row);
     bad=s.rank<4*(d+1);
   }
   if(d+1>=3&&bad)cout<<axis<<" "<<d+1<<" "<<J<<'\n';
   if(d+1<maxdepth)rec(J,d+1,k+1,bad);
 }
}
int main(int argc,char**argv){
 for(int i=1;i<mod;i++)for(int j=1;j<mod;j++)if(i*j%mod==1){inv[i]=j;break;}
 if(argc!=2)return 2;
 maxdepth=atoi(argv[1]);if(maxdepth>6||maxdepth<3)return 2;
 for(axis=0;axis<3;axis++){
  for(auto& M:G)for(auto& r:M)for(auto& x:r){cin>>x;x=(x%mod+mod)%mod;}
  rec(0,0,0,false);cerr<<"axis "<<axis<<" done\n";
 }
}
