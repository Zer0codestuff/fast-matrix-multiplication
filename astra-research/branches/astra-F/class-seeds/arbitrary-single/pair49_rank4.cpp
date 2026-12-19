#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <vector>
#include <chrono>
using U=uint64_t;
struct W {std::array<U,4>a{}; U c=0;};
void add(W& x,const W& y){for(int i=0;i<4;i++)x.a[i]^=y.a[i];x.c^=y.c;}
unsigned row(const W& x,int i){return (x.a[i/4]>>(16*(i%4)))&65535;}
struct S {std::array<int,65536> idx;std::vector<std::pair<unsigned,W>>val;};
static std::array<S,16> block;
static U nodes=0,cap=0,nr[5]{};
static std::vector<std::pair<U,unsigned>>out;
void rec(int i,const W& x,std::array<unsigned,4> P,unsigned r){
 if(cap&&(++nodes>cap))return;
 if(i==16){++nr[r];out.push_back({x.c,r});return;}
 unsigned z=row(x,i);const S& L=block[i];
 std::array<unsigned,16> U{};unsigned k=1;
 for(unsigned j=0;j<r;j++){for(unsigned t=0;t<k;t++)U[k+t]=U[t]^P[j];k*=2;}
 if(r==4){
  for(unsigned t:U){
   int p=L.idx[t^z];if(p<0)continue;
   W y=x;add(y,L.val[p].second);
   rec(i+1,y,P,r);
   if(cap&&nodes>cap)return;
  }
 }else{
  for(const auto &[u,v]:L.val){
   unsigned t=u^z;W y=x;add(y,v);
   if(std::find(U.begin(),U.begin()+k,t)==U.begin()+k){P[r]=t;rec(i+1,y,P,r+1);}
   else rec(i+1,y,P,r);
   if(cap&&nodes>cap)return;
  }
 }
}
int main(int argc,char **argv){
 cap=argc>1?std::stoull(argv[1]):1000000000;
 unsigned n=argc>2?std::stoull(argv[2]):49; std::vector<unsigned>A(n),B(n);for(auto& x:A)std::cin>>x;for(auto&x:B)std::cin>>x;
 std::vector<std::pair<unsigned,unsigned>>Q;Q.reserve(65535);
 for(unsigned q=1;q<65536;q++){
  unsigned P[16]{},r=0;
  for(unsigned i=0;i<n;i++)if(__builtin_parity(q&A[i])){
   unsigned z=B[i];while(z){int k=31-__builtin_clz(z);if(!P[k]){P[k]=z;++r;break;}z^=P[k];}
  }
  Q.push_back({r,q});
 }
 std::sort(Q.begin(),Q.end());
 unsigned P[16]{};
 std::vector<unsigned> X;
 for(auto [r,q]:Q){
  unsigned z=q;
  while(z){int k=31-__builtin_clz(z);if(!P[k]){P[k]=z;X.push_back(q);break;}z^=P[k];}
  if(X.size()==16)break;
 }
 if(X.size()!=16)return 2;
 std::vector<W>G(n);
 for(unsigned i=0;i<n;i++){
  G[i].c=U(1)<<i;
  for(int j=0;j<16;j++)if(__builtin_parity(A[i]&X[j]))G[i].a[j/4]|=U(B[i])<<(16*(j%4));
 }
 std::cout<<"row_blocks";
 for(int i=0;i<16;i++){
  std::array<W,16>P;bool seen[16]{};std::vector<W>K;std::vector<std::pair<unsigned,W>>U0;
  for(auto v:G){
   unsigned q=row(v,i);
   while(q){
    int j=31-__builtin_clz(q);
    if(!seen[j]){seen[j]=true;P[j]=v;U0.push_back({q,v});break;}
    add(v,P[j]);q=row(v,i);
   }
   if(!q)K.push_back(v);
  }
  G.swap(K);auto& L=block[i];L.idx.fill(-1);L.val.push_back({0,W{}});L.idx[0]=0;
  for(auto [q,v]:U0){
   size_t n=L.val.size();
   for(size_t j=0;j<n;j++){
    auto [z,x]=L.val[j];add(x,v);z^=q;L.idx[z]=L.val.size();L.val.push_back({z,x});
   }
  }
  std::cout<<" "<<L.val.size();
 }
 if(!G.empty())return 3;
 std::cout<<"\n"<<std::flush;
 auto t=std::chrono::steady_clock::now();rec(0,W{},std::array<unsigned,4>{},0);
 double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();
 std::cout<<"summary nodes "<<nodes<<" cap "<<cap;
 for(unsigned i=0;i<5;i++)std::cout<<" rank"<<i<<" "<<nr[i];
 std::cout<<" seconds "<<sec<<"\n";
 for(auto [c,r]:out)std::cout<<c<<" "<<r<<"\n";
}
