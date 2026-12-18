#include <array>
#include <vector>
#include <iostream>
#include <fstream>
#include <cstdint>
#include <cassert>
#include <unordered_set>
using namespace std;
using u=uint64_t;
struct Lin{
 array<int,8>B{};int d=0;
 void add(int v){while(v){int k=31-__builtin_clz(v);if(B[k])v^=B[k];else{B[k]=v;++d;return;}}}
};
u trans(u x){u r=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)if((x>>(8*i+j))&1)r|=1ull<<(8*j+i);return r;}
u I=0x8040201008040201ull;
int ev(u m,int x){int a=0;while(x){int j=__builtin_ctz(x);x^=1<<j;a^=(m>>(8*j))&255;}return a;}
int rank8(u m){Lin S;for(int j=0;j<8;j++)S.add((m>>(8*j))&255);return S.d;}
u sq(u m){u r=0;for(int j=0;j<8;j++)r|=u(ev(m,(m>>(8*j))&255))<<(8*j);return r;}
struct Record{u r;int q,rank;};
int main(int argc,char**argv){
 assert(argc==2);ifstream in(argv[1],ios::binary);assert(in);
 vector<array<int,8>> U;
 for(int x=1;x<256;x++)for(int y=x+1;y<256;y++)if((x^y)>y){
  Lin T;for(int z=1;z<256&&T.d<6;z++)if(!__builtin_parity(unsigned(z&x))&&!__builtin_parity(unsigned(z&y)))T.add(z);
  assert(T.d==6);U.push_back(T.B);
 }
 assert(U.size()==10795);
 array<u,256>M{};array<int,256>L{};array<bool,256>present{};
 int light,q,lo;u m;while(cin>>light>>q>>lo>>m){present[q]=true;M[q]=trans(m);L[q]=lo;}
 array<unordered_set<u>,256>A;
 array<array<int,3>,256>cnt{};Record z;
 while(in.read(reinterpret_cast<char*>(&z),sizeof(z))){
  auto [r,q,k]=z;assert(present[q]&&k>=1&&k<=2&&rank8(r)==k&&sq(M[q]^r)==(M[q]^r));
  assert(A[q].insert(r).second);cnt[q][k]++;
 }
 long long total1=0,total2=0;
 for(q=1;q<256;q++)if(present[q]){
  m=M[q];int lb=max((rank8(m)+rank8(m^I)-8+1)/2,(rank8(m^sq(m))+1)/2);
  assert(lb>=L[q]);if(lb>2){assert(cnt[q][1]==0&&cnt[q][2]==0);continue;}
  long long census=0;array<int,256>E{};for(int x=0;x<256;x++)E[x]=ev(m,x);
  for(auto B:U){
   Lin X,Y,Z;
   for(int b:B)if(b){int a=E[b],c=a^b;X.add(a);Y.add(c);Z.add(a);Z.add(c);}
   int a=X.d,b=Y.d,c=8-a-b;if(Z.d!=a+b)continue;
   switch(c){case 0:census++;break;case 1:census+=(1<<a)+(1<<b);break;case 2:census+=(1<<(2*a))+(1<<(2*b))+6*(1<<(a+b));break;default:assert(false);}
  }
  long long n1=0;
  if(lb<=1)for(int a=1;a<256;a++)for(int b=1;b<256;b++){
   u r=0;for(int j=0;j<8;j++)if(b>>j&1)r|=u(a)<<(8*j);
   n1+=(sq(m^r)==(m^r));
  }
  int n0=sq(m)==m;
  assert(cnt[q][1]==n1);assert(cnt[q][2]==census-n0*10795-n1*127);
  total1+=cnt[q][1];total2+=cnt[q][2];
 }
 cout<<"VERIFIED exact distinct radius1/radius2 census, light "<<light<<" "<<total1<<" "<<total2<<"\n";
}
