#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <chrono>
using U=uint32_t;
struct Basis {
 std::array<U,25> b{};
 int d=0;
 U red(U x) const {for(int p=24;p>=0;--p) if((x>>p&1)&&b[p])x^=b[p];return x;}
 void add(U x){x=red(x);if(x){b[31-__builtin_clz(x)]=x;++d;}}
 U key(U x)const {x=red(x);U y=0;int q=0;for(int p=0;p<25;++p)if(!b[p]) {if(x>>p&1)y|=1u<<q;++q;}return y;}
};
U lift(U x,int n0,int start){
 U v=0;for(int i=0;i<n0;i++)for(int j=0;j<n0;j++)if(x>>(i*n0+j)&1)v|=1u<<((i+start)*5+j+start);return v;
}
int main(int argc,char **argv){
 if(argc!=4&&argc!=5)return 2;
 Basis B;std::array<U,5> w;
 for(int k=0;k<3;k++)w[k]=lift(std::atoi(argv[k+1]),3,0);
 w[3]=lift(9,2,3);w[4]=lift(argc==5?std::atoi(argv[4]):2,2,3);
 for(auto x:w)B.add(x);
 if(B.d!=5)return 3;
 std::vector<std::vector<U>> P(1<<20);std::vector<uint8_t> N(1<<20);
 U off=0;for(int i=0;i<5;i++)for(int j=0;j<5;j++)if((i<3)!=(j<3))off|=1u<<(5*i+j);
 std::vector<U>L;
 for(U a=1;a<32;a++)for(U b=1;b<32;b++){
  U x=0;for(int j=0;j<5;j++)if(b>>j&1)x|=a<<(5*j);
  U y=B.key(x);P[y].push_back(x);
  if(!N[y]++&&y)L.push_back(y);
 }
 std::sort(L.begin(),L.end());long long considered=0,passed_count=0,min_spaces=0;
 int n=L.size(); std::printf("classes %d native_points %d\n",n,N[0]);std::fflush(stdout);
 auto hor=std::chrono::steady_clock::now()+std::chrono::seconds(70);
 for(int i=0;i<n;i++){
  if(std::chrono::steady_clock::now()>hor){std::printf("timeout i %d\n",i);return 4;}
  U a=L[i];
  for(int j=i+1;j<n;j++){
   U b=L[j],ab=a^b;
   if(N[ab]&&ab<b)continue;
   for(int k=j+1;k<n;k++){
    U c=L[k],ac=a^c,bc=b^c,abc=ab^c;
    if(ab==c)continue;
    int count=N[0]+N[a]+N[b]+N[c]+N[ab]+N[ac]+N[bc]+N[abc];
    if(count<8)continue;
    ++passed_count;
    if((N[ac]&&ac<c)||(N[bc]&&bc<c)||(N[abc]&&abc<c))continue;
    ++considered;
    Basis f;bool mixed=false;std::vector<U> terms;
    for(U q:{0u,a,b,c,ab,ac,bc,abc})for(U x:P[q]){f.add(x);terms.push_back(x);mixed|=(x&off)!=0;}
    if(f.d!=8)continue;
    ++min_spaces;
    if(mixed){
      std::printf("MIXED rank8 witness\nW");
      for(U x:w)std::printf(" %u",x);
      std::printf("\nR1span");for(U x:terms)std::printf(" %u",x);
      std::printf("\n");return 0;
    }
   }
  }
 }
 std::printf("complete triples_cardinality %lld considered_unique %lld minimum_spaces %lld mixed 0\n",passed_count,considered,min_spaces);return 0;
}
