#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>
using I=int64_t;using V=std::array<I,4>;
struct Space{
 std::array<V,4> B{};int n=0;
 static void norm(V &v){
  I g=0;for(I x:v){g=std::gcd(g,x);if(g==1)return;}
  if(g>1)for(I &x:v)x/=g;
 }
 V red(V v)const{
  for(int j=0;j<4;++j)if(v[j]&&B[j][j]){
   I a=v[j],b=B[j][j],g=std::gcd(a,b);a/=g;b/=g;
   for(int k=j;k<4;++k){__int128 x=__int128(b)*v[k]-__int128(a)*B[j][k];
    assert(x>std::numeric_limits<I>::min()&&x<std::numeric_limits<I>::max());v[k]=I(x);
   }
   norm(v);
  }
  return v;
 }
 void add(V v){
  v=red(v);for(int i=0;i<4;++i)if(v[i]){assert(!B[i][i]);norm(v);B[i]=v;++n;return;}
 }
 bool contains(V v)const{return red(v)==V{};}
};
int main(int argc,char**argv){
 if(argc<3)return 1;
 std::ifstream in(argv[1]);std::array<int,3>D;for(int &x:D)in>>x;
 std::vector<std::array<std::vector<I>,3>>V0(313);
 for(auto &W:V0)for(int k=0;k<3;++k){W[k].resize(D[k]);for(I &x:W[k])in>>x;}
 std::ifstream ss(argv[2]);std::string headline;std::getline(ss,headline);std::cout<<headline<<"\n";
 int secs=argc>3?std::stoi(argv[3]):60;auto start=std::chrono::steady_clock::now();
 long count=0,un=0;bool end=false;
 std::array<int,4>S{};
 while(ss>>S[0]>>S[1]>>S[2]>>S[3]){
  ++count;
  if((count%1000==0)&&std::chrono::steady_clock::now()-start>std::chrono::seconds(secs)){end=true;break;}
  std::array<int,4>col{};
  for(int k=0;k<3;++k){
   Space B;for(int j=0;j<D[k]&&B.n<4;++j)B.add({V0[S[0]][k][j],V0[S[1]][k][j],V0[S[2]][k][j],V0[S[3]][k][j]});
   if(B.n==4){for(auto &u:col)++u;}
   else for(int i=0;i<4;++i){V x{};x[i]=1;col[i]+=B.contains(x);}
   if(*std::max_element(col.begin(),col.end())>=2)break;
  }
  if(*std::max_element(col.begin(),col.end())<2){++un;std::cout<<"open";for(int i:S)std::cout<<' '<<i;std::cout<<"\n";}
 }
 std::cout<<"FINAL "<<(end?"incomplete":"complete")<<" checked "<<count<<" unpeelable "<<un<<"\n";
}
