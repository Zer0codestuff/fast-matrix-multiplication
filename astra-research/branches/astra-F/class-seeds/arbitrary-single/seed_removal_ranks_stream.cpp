#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <cstdlib>
using U=uint64_t;
struct Key {
 std::array<std::array<U,4>,3> m{};
 bool operator==(const Key& k)const{return m==k.m;}
};
struct Hash {
 size_t operator()(const Key& k)const {
  U z=0xa417925bcde17307ULL;
  for(auto a:k.m)for(U x:a)if(x)z^=x+0x9e3779b97f4a7c15ULL+(z<<6)+(z>>2);
  return size_t(z);
 }
};
static std::unordered_map<Key,std::pair<U,std::array<unsigned,8>>,Hash> table;
static unsigned k,N;
static std::array<std::array<unsigned,3>,47>D{};
static std::array<std::array<unsigned,16>,3>pivot{},repr{};
static std::array<std::array<unsigned,8>,3>K{};
static std::array<unsigned,3>nel{};
static std::array<unsigned,8>cur{};
static U independent=0;
static U cnt[9][9][9]{};
void rec(unsigned j,unsigned lo){
 if(j==k){
  ++cnt[k-nel[0]][k-nel[1]][k-nel[2]];return;
  Key q;
  for(unsigned m=0;m<3;m++)if(nel[m]){
   unsigned sy[256]{},h=1;
   for(unsigned i=0;i<nel[m];i++){for(unsigned t=0;t<h;t++)sy[h+t]=sy[t]^K[m][i];h*=2;}
   for(unsigned i=1;i<h;i++){unsigned a=sy[i];q.m[m][a/64]|=U(1)<<(a%64);}
  }
  std::sort(q.m.begin(),q.m.end());
  auto [it,ins]=table.try_emplace(q,0,cur);++it->second.first;
  return;
 }
 for(unsigned i=lo;i+k-j<=N;i++){
  cur[j]=i;int p[3];
  for(unsigned m=0;m<3;m++){
   unsigned x=D[i][m],z=1u<<j;
   while(x){
    int q=31-__builtin_clz(x);
    if(!pivot[m][q]){p[m]=q;pivot[m][q]=x;repr[m][q]=z;break;}
    x^=pivot[m][q];z^=repr[m][q];
   }
   if(!x){p[m]=-1;K[m][nel[m]++]=z;}
  }
  rec(j+1,i+1);
  for(unsigned m=0;m<3;m++){if(p[m]<0)--nel[m];else pivot[m][p[m]]=0;}
 }
}
int main(int argc,char**argv){
 if(argc!=2)return 1;k=std::stoul(argv[1]);if(k<3||k>8)return 2;
 std::cin>>N;if(N!=47)return 3;
 for(unsigned i=0;i<N;i++)for(unsigned m=0;m<3;m++)std::cin>>D[i][m];
 rec(0,0);
 for(unsigned a=0;a<=k;a++)for(unsigned b=0;b<=k;b++)for(unsigned c=0;c<=k;c++)if(cnt[a][b][c])std::cout<<a<<" "<<b<<" "<<c<<" "<<cnt[a][b][c]<<"\n";
 std::cout<<"independent "<<independent<<" rawtypes "<<table.size()<<"\n";
 for(auto& [key,v]:table){
  std::cout<<v.first<<" ";for(auto a:key.m)for(auto x:a)std::cout<<x<<" ";
  for(unsigned i=0;i<k;i++)std::cout<<v.second[i]<<" ";
  std::cout<<"\n";
 }
}
