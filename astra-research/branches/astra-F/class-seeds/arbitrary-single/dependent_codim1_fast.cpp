#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
#include <cstdlib>
using U=uint64_t;
struct Row{
 std::array<U,64> p{};
 std::array<unsigned,64> v{};
 U seen=0;
 int rk=0;
 bool put(U a,unsigned &w){
  while(a){
   int j=63-__builtin_clzll(a);
   if(!(seen>>j&1)){seen|=U(1)<<j;p[j]=a;v[j]=w;++rk;return true;}
   a^=p[j];w^=v[j];
  }
  return false;
 }
 U red(U a,unsigned &w)const{
  U t=seen;
  while(t){int j=63-__builtin_clzll(t);if((a>>j)&1){a^=p[j];w^=v[j];}t^=U(1)<<j;}
  return a;
 }
 bool solve(U a,unsigned &w)const{
  while(a){
   int j=63-__builtin_clzll(a);
   if(!(seen>>j&1))return false;
   a^=p[j];w^=v[j];
  }
  return true;
 }
};
struct D {U word;unsigned ab,tag;};
struct Tiny{
 std::array<unsigned,8> p{};
 unsigned rank=0;
 void add(unsigned x){
  while(x){int j=31-__builtin_clz(x);if(!p[j]){p[j]=x;++rank;return;}x^=p[j];}
 }
 void join(const Tiny& t){for(auto x:t.p)if(x)add(x);}
};
struct Bucket {std::vector<D> all;Tiny within;unsigned rep=0;};
static unsigned n,r,lim;static std::array<U,8>T{};
static std::array<std::array<unsigned,3>,8>old{};
static std::set<std::array<unsigned,9>> sol;
static U planes=0,onebucket=0,checked=0,fits=0;
U mat(unsigned a,unsigned b){U z=0;while(a){int j=__builtin_ctz(a);z|=U(b)<<(j*n);a&=a-1;}return z;}
unsigned enc(unsigned a,unsigned b,unsigned c){return a|(b<<n)|(c<<(2*n));}
static std::array<D,9>V{};
void solveV(unsigned ker){
 ++checked;
 Row E;unsigned K=0;
 for(unsigned i=0;i<r;i++){unsigned v=1u<<i;if(!E.put(V[i].word,v)){if(!ker||K)return;K=v;}}
 if(unsigned(E.rk)!=r-ker)return;
 std::array<unsigned,9>Z{};
 for(unsigned j=0;j<n;j++){
  unsigned x=0;
  if(!E.solve(T[j],x))return;
  while(x){int i=__builtin_ctz(x);Z[i]^=1u<<j;x&=x-1;}
 }
 ++fits;
 for(unsigned f=0;f<(ker?lim:1);f++){
  std::array<unsigned,9> R{};bool ok=true;
  for(unsigned i=0;i<r;i++){
   unsigned c=Z[i]^((K>>i&1)?f:0);
   if(!c){ok=false;break;}
   R[i]=V[i].ab|(c<<(2*n));
  }
  if(!ok)continue;
  std::sort(R.begin(),R.begin()+r);
  if(std::adjacent_find(R.begin(),R.begin()+r)==R.begin()+r)sol.insert(R);
 }
}
void rec(const std::vector<D>&L,unsigned i,unsigned k,unsigned ker){
 if(i==r){solveV(ker);return;}
 if(!ker){
  for(;k+r-i<=L.size();k++){V[i]=L[k];rec(L,i+1,k+1,ker);}
 }else{
  for(;k<L.size();k++){V[i]=L[k];rec(L,i+1,k,ker);}
 }
}
int main(int argc,char**argv){
 if(argc<2)return 1;
 n=atoi(argv[1]);r=n+1;lim=1u<<n;if(n<4||n>8||argc!=int(2+3*n))return 2;
 for(unsigned i=0;i<n;i++)for(unsigned j=0;j<3;j++)old[i][j]=atoi(argv[2+3*i+j]);
 for(unsigned i=0;i<n;i++)for(unsigned j=0;j<n;j++)if(old[i][2]>>j&1)T[j]^=mat(old[i][0],old[i][1]);
 Row W;for(unsigned i=0;i<n;i++){unsigned z=1u<<i;W.put(T[i],z);}if(unsigned(W.rk)!=n-1)return 3;
 std::unordered_map<U,Bucket>B;B.reserve(lim*lim*2);
 for(unsigned a=1;a<lim;a++)for(unsigned b=1;b<lim;b++){
  U x=mat(a,b);unsigned z=0;U w=W.red(x,z);auto& R=B[w];
  if(R.all.empty())R.rep=z;else R.within.add(z^R.rep);
  R.all.push_back({x,a|(b<<n),z});
 }
 const auto& inside=B.at(0).all;if(inside.size()>n-3)return 4;
 Tiny pure;for(auto& x:inside)pure.add(x.tag);
 for(unsigned j=0;j<n;j++)for(unsigned m=0;m<3;m++)for(unsigned d=1;d<lim;d++){
  if(d==old[j][m])continue;
  std::array<unsigned,9>R{};
  for(unsigned i=0;i<n;i++)R[i]=enc(old[i][0],old[i][1],old[i][2]);
  auto a=old[j],b=a;a[m]=d;b[m]^=d;R[j]=enc(a[0],a[1],a[2]);R[n]=enc(b[0],b[1],b[2]);
  std::sort(R.begin(),R.begin()+r);sol.insert(R);
 }
 std::vector<std::pair<U,const Bucket*>> L;for(auto& [x,b]:B)if(x)L.push_back({x,&b});
 for(auto [s,A]:L){
  Tiny pp=pure;pp.join(A->within);
  if(inside.size()+A->all.size()>=n&&pp.rank==n-1){
   auto v=inside;v.insert(v.end(),A->all.begin(),A->all.end());++onebucket;rec(v,0,0,1);
  }
  if(A->all.size()<2)continue;
  for(auto [t,U0]:L){
   if(s==t||(t<s&&U0->all.size()>1))continue;
   U u=s^t;auto it=B.find(u);const Bucket*U1=it==B.end()?nullptr:&it->second;
   if(U1&&(u<t||(u<s&&U1->all.size()>1)))continue;
   if(inside.size()+A->all.size()+U0->all.size()+(U1?U1->all.size():0)<r)continue;
   Tiny tt=pp;tt.join(U0->within);
   if(U1){tt.join(U1->within);tt.add(A->rep^U0->rep^U1->rep);}
   if(tt.rank!=n-1)continue;
   auto v=inside;v.insert(v.end(),A->all.begin(),A->all.end());v.insert(v.end(),U0->all.begin(),U0->all.end());if(U1)v.insert(v.end(),U1->all.begin(),U1->all.end());
   ++planes;rec(v,0,0,0);
  }
 }
 std::cout<<"buckets "<<B.size()<<" planes "<<planes<<" single "<<onebucket<<" checked "<<checked<<" matrixfits "<<fits<<" endpoints "<<sol.size()<<"\n";
 for(auto& R:sol){for(unsigned i=0;i<r;i++)std::cout<<R[i]<<" ";std::cout<<"\n";}
}
