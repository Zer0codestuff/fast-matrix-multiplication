#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
#include <functional>
using U=uint32_t;
using Base=std::array<U,4>;
int dot(U a,U b){return __builtin_popcount(a&b)&1;}
int rank(std::vector<U> v){
 U B[16]={};int n=0;for(U x:v)while(x){int i=__builtin_ctz(x);if(B[i])x^=B[i];else{B[i]=x;n++;break;}}
 return n;
}
U flip(U x){U t=0;for(unsigned i=0;i<3;i++)for(unsigned j=0;j<3;j++)t|=(x>>(3*i+j)&1)<<(3*j+i);return t;}
unsigned image(U x){
 unsigned bits=0;for(U mask=0;mask<8;mask++){U y=0;for(U i=0;i<3;i++)y|=dot((x>>(3*i))&7,mask)<<i;bits|=1u<<y;}
 return bits;
}
unsigned codim(U mask){return __builtin_ctz(__builtin_popcount(mask));}
std::array<U,32> dual(Base E){
 std::array<U,32>M{};std::vector<U>B;
 for(U x=1;x<512;x++)if(std::all_of(E.begin(),E.end(),[&](U a){return !dot(a,x);})){
  auto S=B;S.push_back(x);if(rank(S)>int(B.size()))B=S;
 }
 assert(B.size()==5);
 for(U f=1;f<32;f++){U t=0;for(U p=f;p;p&=p-1)t^=B[__builtin_ctz(p)];M[f]=t;}
 return M;
}
std::array<U,32> sig{};
constexpr U lsb=0x155;
U add(U a,U b){return (a^b) ^ (((a&b)&lsb)<<1);}
U neg(U a){return a^((a&lsb)<<1);}
struct Counts {unsigned integer=0,nonnegative=0,local=0;};
void generate(unsigned depth,unsigned lo,U s,U packed,const std::function<void(U,U)>&F){
 if(!depth){F(s,packed);return;}
 for(unsigned i=lo;i<32;i++)generate(depth-1,i,add(s,sig[i]),(packed<<5)|i,F);
}
Counts solve(Base E){
 std::array<U,32>M=dual(E),Left{},Right{},r{};unsigned sum=0;
 for(unsigned f=1;f<32;f++){Left[f]=image(M[f]);Right[f]=image(flip(M[f]));r[f]=2*codim(Left[f]);sum+=r[f];}
 Counts C;if(sum>144)return C;
 for(U parity=0;parity<32;parity++){
  unsigned mass=sum+(parity?16:0);
  if(mass>144)continue;
  unsigned slack=(144-mass)/2,k=slack/2;assert(slack<=10);
  std::array<U,32> w0{},need{},b{};
  for(U i=0;i<32;i++)w0[i]=r[i]+dot(i,parity);
  for(U v=1;v<32;v++){
   for(U f=1;f<32;f++)if(dot(v,f))b[v]+=w0[f];
   assert(b[v]%2==0);need[v]=(4-(b[v]/2)%4)%4;
  }
  std::array<std::array<U,5>,5>Q{};
  U query=0;unsigned t=10;
  for(unsigned i=0;i<5;i++){
   query|=need[1u<<i]<<(2*i);
   for(unsigned j=i+1;j<5;j++){
    Q[i][j]=(need[(1u<<i)|(1u<<j)]+8-need[1u<<i]-need[1u<<j])%4;
    if(Q[i][j]%2){query|=1u<<25;}
    query|=(Q[i][j]/2)<<t++;
   }
  }
  bool ok=(query>>25)==0;
  for(U v=1;v<32&&ok;v++){
   unsigned x=0;for(unsigned i=0;i<5;i++)if(v>>i&1){
    x+=need[1u<<i];for(unsigned j=i+1;j<5;j++)if(v>>j&1)x+=Q[i][j];
   }
   if(x%4!=need[v])ok=false;
  }
  if(!ok)continue;
  std::unordered_multimap<U,U> H;
  generate(k,1,0,0,[&](U s,U z){H.emplace(s,z);});
  generate(slack-k,1,0,0,[&](U s,U y){
   auto [a,c]=H.equal_range(add(query,neg(s)));
   for(auto i=a;i!=c;i++){
    auto x=i->second;
    if(k&&slack>k&&(x&31)>(y>>(5*(slack-k-1))))continue;
    std::array<U,32> w=w0;while(x){w[x&31]+=2;x>>=5;}x=y;while(x){w[x&31]+=2;x>>=5;}
    std::array<int,32> m{};bool nonneg=true;
    for(U v=1;v<32;v++){
     unsigned a=0;for(U f=1;f<32;f++)if(dot(v,f))a+=w[f];
     assert(a%8==0);m[v]=int(a/8)-9;if(m[v]<0)nonneg=false;
    }
    ++C.integer;if(!nonneg)continue;++C.nonnegative;
    bool ok1=true;
    unsigned total=0;
    for(U f=1;f<32;f++){unsigned z=0;for(U v=1;v<32;v++)if(dot(f,v))z+=m[v];assert(z==w[f]);}
    for(U v=1;v<32;v++)if(m[v]){
     total+=m[v];unsigned A=255,B=255;bool live=false;
     for(U f=1;f<32;f++)if(w[f]==r[f]&&dot(v,f)){A&=Left[f];B&=Right[f];live=true;}
     if(live&&(2*std::min(codim(A),codim(B))<unsigned(m[v])))ok1=false;
    }
    assert(total==9);if(ok1)++C.local;
   }
  });
 }
 return C;
}
int main(){
 for(U f=1;f<32;f++){
  U t=10;
  for(unsigned i=0;i<5;i++){
   sig[f]|=((f>>i)&1)<<(2*i);
   for(unsigned j=i+1;j<5;j++)sig[f]|=((f>>i)&(f>>j)&1)<<t++;
  }
 }
 std::map<unsigned,Base>E={
  {29,{1,10,20,68}}, {36,{2,8,20,68}}, {42,{4,11,16,64}}, {55,{2,20,32,68}},
  {57,{3,21,32,68}}, {61,{14,19,33,66}}, {70,{1,12,66,160}}, {71,{1,14,66,160}},
  {72,{1,10,68,160}}, {127,{10,19,96,132}}, {134,{7,35,72,128}}, {143,{13,33,67,129}},
  {158,{15,116,145,257}}, {161,{11,115,148,257}}};
 for(auto &[i,e]:E){auto c=solve(e);std::cout<<i<<" "<<c.integer<<" "<<c.nonnegative<<" "<<c.local<<"\n";assert(c.local==0);}
}
