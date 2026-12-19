#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using U=uint32_t;
using V=std::vector<U>;
static std::array<int,6>C{};
static std::array<int,5>A{},B{},X{};
static std::array<U,32>M{};
static std::unordered_map<U,U> is1;
static std::unordered_map<U,V> shifts;
static std::set<std::array<U,6>> out;
uint64_t total=0,rk4=0,rk5=0;
U dyad(unsigned a,unsigned b){U z=0;for(int i=0;i<5;i++)if(a>>i&1)z|=b<<(5*i);return z;}
const V& allowed(U pat){
 auto it=shifts.find(pat);if(it!=shifts.end())return it->second;
 V L;if(pat){
  int i=__builtin_ctz(pat);
  for(auto [D,p]:is1){
   U E=D^M[i],r=pat&(pat-1);
   for(;r;r&=r-1)if(!is1.count(M[__builtin_ctz(r)]^E))break;
   if(!r)L.push_back(E);
  }
  std::sort(L.begin(),L.end());
 }
 return shifts.emplace(pat,std::move(L)).first->second;
}
void eval(const std::array<int,6>&G,const std::array<int,6>&U0,const std::array<U,4>&E){
 std::array<U,6> R;
 for(int i=0;i<6;i++)R[i]=is1.at(M[U0[i]]^E[G[i]])|(C[i]<<10);
 std::sort(R.begin(),R.end());
 if(std::adjacent_find(R.begin(),R.end())==R.end())out.insert(R);
}
void row(void){
 unsigned seen=0;std::array<int,5>P{},W{};std::vector<int>K;
 for(int i=0;i<6;i++){
  int x=C[i],z=1<<i;
  while(x){
   int p=31-__builtin_clz(x);
   if(!(seen>>p&1)){seen|=1u<<p;P[p]=x;W[p]=z;break;}
   x^=P[p];z^=W[p];
  }
  if(!x)K.push_back(z);
 }
 if(K.size()>2)return;
 std::array<int,6>U0{},G{};
 for(int j=0;j<5;j++){
  int x=X[j],z=0;
  while(x){
   int p=31-__builtin_clz(x);
   if(!(seen>>p&1))return;
   x^=P[p];z^=W[p];
  }
  for(int i=0;i<6;i++)if(z>>i&1)U0[i]^=1<<j;
 }
 ++total;
 if(K.size()==1)++rk5;else ++rk4;
 std::array<U,4>patterns{};
 for(int i=0;i<6;i++){
  for(int k=0;k<int(K.size());k++)G[i]|=((K[k]>>i)&1)<<k;
  patterns[G[i]]|=U(1)<<U0[i];
 }
 for(U r=patterns[0];r;r&=r-1)if(!is1.count(M[__builtin_ctz(r)]))return;
 if(K.size()==1){
  for(U a:allowed(patterns[1]))eval(G,U0,{0,a,0,0});
  return;
 }
 // Copy references: rehash doesn't invalidate references to std::unordered_map elements.
 const V& L1=allowed(patterns[1]);const V& L2=allowed(patterns[2]);const V& L3=allowed(patterns[3]);
 std::array<const V*,4> LL{nullptr,&L1,&L2,&L3};
 int p=0,q=0;size_t best=1000000000;
 for(int i=1;i<=3;i++)for(int j=i+1;j<=3;j++)if(patterns[i]&&patterns[j]){
  size_t v=LL[i]->size()*LL[j]->size();if(v<best){best=v;p=i;q=j;}
 }
 if(!p)std::abort();
 int r=p^q;
 for(U a:*LL[p])for(U b:*LL[q]){
  if(patterns[r]&&!std::binary_search(LL[r]->begin(),LL[r]->end(),a^b))continue;
  std::array<U,4>E{};E[p]=a;E[q]=b;E[r]=a^b;
  eval(G,U0,E);
 }
}
void recur(int i,int j){if(i==6){row();return;}for(;j<32;j++){C[i]=j;recur(i+1,j);}}
int main(int argc,char**argv){
 if(argc!=16)return 1;
 for(int j=0;j<5;j++){A[j]=atoi(argv[1+3*j]);B[j]=atoi(argv[2+3*j]);X[j]=atoi(argv[3+3*j]);if(!(A[j]&&B[j]&&X[j]))return 2;}
 for(int j=1;j<32;j++){int k=__builtin_ctz(j);M[j]=M[j&(j-1)]^dyad(A[k],B[k]);}
 for(int a=1;a<32;a++)for(int b=1;b<32;b++)is1.emplace(dyad(a,b),a|(b<<5));
 recur(0,1);
 std::cout<<"summary "<<total<<" C_rank4 "<<rk4<<" C_rank5 "<<rk5<<" solutions "<<out.size()<<" shift_cache "<<shifts.size()<<"\n";
 for(auto& R:out){for(auto x:R)std::cout<<x<<" ";std::cout<<"\n";}
}
