#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using U=uint32_t;
array<array<U,40>,3> col;
array<array<U,24>,3> piv{};
array<uint64_t,10> hits{},tried{};
int maxn;
void visit(int i,int len,unsigned pass,uint64_t m){
  if(len>=3 && pass==7){
    const int k=__builtin_ctzll(m);
    for(int j=k;j<40;j++)if(m&(1ULL<<j))cout<<j<<(j==63?'\n':' ');
    cout<<"\n";++hits[len];
  }
  if(len==maxn)return;
  for(;i<40;i++){
    unsigned q=pass;array<int,3> added={-1,-1,-1};
    for(int j=0;j<3;j++)if(!(pass&(1<<j))){
      auto x=col[j][i];
      while(x){
        int k=31-__builtin_clz(x);auto y=piv[j][k];
        if(!y){added[j]=k;piv[j][k]=x;break;}x^=y;
      }
      if(!x)q|=1<<j;
    }
    ++tried[len+1];visit(i+1,len+1,q,m|(1ULL<<i));
    for(int j=0;j<3;j++)if(added[j]>=0)piv[j][added[j]]=0;
  }
}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);cin>>maxn;assert(3<=maxn&&maxn<=8);for(auto&t:col)for(auto&u:t)cin>>u;visit(0,0,0,0);
for(int i=1;i<=maxn;i++)cerr<<i<<" "<<tried[i]<<" "<<hits[i]<<"\n";
}
