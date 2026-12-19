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
struct V {U a=0,b=0;};
V add(V x,V y){return {(x.a&~(y.a|y.b))|(y.a&~(x.a|x.b))|(x.b&y.b),(x.b&~(y.a|y.b))|(y.b&~(x.a|x.b))|(x.a&y.a)};}
array<array<V,40>,3> col3;
bool dep3(uint64_t q){
    for(int k=0;k<3;k++){
       array<V,24> piv3{};bool hit=false;
       for(uint64_t w=q;w;w &= w-1){
          auto x = col3[k][__builtin_ctzll(w)];U z=x.a|x.b;
          while(z){
             int i=31-__builtin_clz(z);auto b=piv3[i];if(!(b.a|b.b)){piv3[i]=x;break;}
             x=add(x, ((x.a^b.a)&(1u<<i)) ? b : V{b.b,b.a});z=x.a|x.b;
          }
          if(!z){hit=true;break;}
       }
       if(!hit)return false;
    }
    return true;
}
void visit(int i,int len,unsigned pass,uint64_t m){
  if(len>=3 && pass==7 && dep3(m)){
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
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);cin>>maxn;assert(3<=maxn&&maxn<=9);for(auto&t:col)for(auto&u:t)cin>>u;for(auto&t:col3)for(auto&u:t)cin>>u.a>>u.b;visit(0,0,0,0);
for(int i=1;i<=maxn;i++)cerr<<i<<" "<<tried[i]<<" "<<hits[i]<<"\n";
}
