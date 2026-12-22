#include <array>
#include <vector>
#include <fstream>
#include <algorithm>
#include <iostream>
using namespace std;
constexpr int mod=251, n=48, D=64;
array<int,mod> inverse;
using Row=array<int,D>;
using Space=array<Row,D>;
struct Span{
  Space a{};
  array<int,D> ix{};
  int rank=0;
  bool insert(Row r){
    for (int j=0;j<D;j++) {
      if(!r[j]) continue;
      if(!ix[j]){
        int inv=inverse[r[j]];
        for(int k=j;k<D;k++)r[k]=r[k]*inv%mod;
        a[j]=r;ix[j]=1;rank++;return true;
      }
      int f=r[j];r[j]=0;
      for(int k=j+1;k<D;k++)r[k]=(r[k]+mod*mod-f*a[j][k])%mod;
    }
    return false;
  }
};
long long cnt[5][4]{};
array<array<Row,4>,n> G;
vector<vector<int>> hits;
int maxdepth=4,ax=0;
void seek(vector<int>& I,int low,const Span&W){
 if(int(I.size())==maxdepth)return;
 for(int i=low;i<n;i++){
   Span S=W;int old=S.rank;
   for(auto& row:G[i])S.insert(row);
   I.push_back(i);int k=I.size();
   if(S.rank-old<4){for(auto j:I)cout<<j<<' ';cout<<": "<<ax<<' '<<S.rank<<'\n';hits.push_back(I);cnt[k][3]++;}
   else seek(I,i+1,S);
   cnt[k][0]++;
   I.pop_back();
 }
}
int main(int argc,char**argv){
 for(int i=1;i<mod;i++)for(int j=1;j<mod;j++)if(i*j%mod==1){inverse[i]=j;break;}
 if(argc>1)maxdepth=atoi(argv[1]);
 for(ax=0;ax<3;ax++){
   for(auto& A:G)for(auto& R:A)for(auto& x:R){cin>>x;x=(x%mod+mod)%mod;}
   vector<int>I;seek(I,0,Span());
   cerr<<"axis "<<ax<<" triple "<<cnt[3][0]<<" four "<<cnt[4][0]<<" hits "<<hits.size()<<endl;
 }
}
