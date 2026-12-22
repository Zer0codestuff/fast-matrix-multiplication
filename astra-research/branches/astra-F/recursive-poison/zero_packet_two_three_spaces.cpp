#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using U=unsigned;
using Q=uint64_t;
using X=__uint128_t;
unsigned high(X x){assert(x);return x>>64?127-std::countl_zero(Q(x>>64)):63-std::countl_zero(Q(x));}
U parity(U x){return std::popcount(x)&1;}
using A=std::array<U,9>;
struct Chart{
 U d;
 std::array<U,512> off{};
 std::vector<char> seen;
 std::array<std::array<U,9>,512> free{};
 std::array<std::array<U,9>,512> shift{};
 std::array<std::array<U,512>,512> comp{};
 std::array<std::array<U,512>,4> gen{};
 U encode(A a)const{
  U p=0; for(U j=0;j<d;j++){assert(a[j]);p|=1u<<std::countr_zero(a[j]);}
  U x=off[p];
  for(U j=0;j<d;j++)x+=comp[free[p][j]][a[j]]<<shift[p][j];
  assert(x<seen.size());
  return x;
 }
 Chart(U d):d(d){
  U total=0;
  for(U p=0;p<512;p++)if(std::popcount(p)==d){
   U f=0;off[p]=total;
   for(U q=p,j=0;q;q&=q-1,j++){
    U i=std::countr_zero(q),mask=511^p;
    free[p][j]=mask&~((1u<<(i+1))-1);
    shift[p][j]=f; f+=std::popcount(free[p][j]);
   }
   total+=1u<<f;
  }
  seen.resize(total);
  for(U mask=0;mask<512;mask++)for(U x=0;x<512;x++){
   U r=0;
   for(U q=mask,j=0;q;q&=q-1,j++)r|=((x>>std::countr_zero(q))&1)<<j;
   comp[mask][x]=r;
  }
  for(U x=1;x<512;x++){
   const U k=std::countr_zero(x),i=k/3,j=k%3,rest=x&(x-1);
   gen[0][x]=gen[0][rest]^(1u<<(3*((i+1)%3)+j));
   gen[1][x]=gen[1][rest]^(1u<<k)^(i==0?1u<<(3+j):0u);
   gen[2][x]=gen[2][rest]^(1u<<(3*i+(j+1)%3));
   gen[3][x]=gen[3][rest]^(1u<<k)^(j==0?1u<<(3*i+1):0u);
  }
  for(U axis=0;axis<2;axis++){
   std::set<A> seen; std::vector<A> q{A{1,2,4}};seen.insert(q[0]);
   for(U i=0;i<q.size();i++) for(U r=0;r<2;r++){
    A b=q[i];
    for(U j=0;j<3;j++){
     if(axis) {b[j]=gen[2+r][b[j]];continue;}
     U x=b[j],w=(x&1)|((x&2)<<2)|((x&4)<<4);
     U z=gen[r][w];b[j]=(z&1)|((z>>2)&2)|((z>>4)&4);
    }
    if(seen.insert(b).second)q.push_back(b);
   }
   assert(q.size()==168);
  }
 }
 static A canon(A a,U d){
  A b{};
  for(U j=0;j<d;j++){
   U x=a[j];
   while(x){U p=std::countr_zero(x);if(!b[p]){b[p]=x;break;}x^=b[p];}
   assert(x);
  }
  for(int p=8;p>=0;p--)if(b[p])for(int j=0;j<p;j++)if(b[j]>>p&1)b[j]^=b[p];
  A r{};U j=0;for(U x:b)if(x)r[j++]=x;
  assert(j==d);return r;
 }
 static A dual(A a,U d){
  U p=0;for(U j=0;j<d;j++)p|=1u<<std::countr_zero(a[j]);
  A b{};U n=0;
  for(U i=0;i<9;i++)if(!(p>>i&1)){
   U x=1u<<i;
   for(U j=0;j<d;j++)if(a[j]>>i&1)x|=1u<<std::countr_zero(a[j]);
   for(U j=0;j<d;j++)assert(!parity(x&a[j]));
   b[n++]=x;
  }
  assert(n==9-d);return canon(b,n);
 }
 Q pack(A a)const{Q x=0;for(U j=0;j<d;j++)x|=Q(a[j])<<(9*j);return x;}
 A unpack(Q x)const{A a{};for(U j=0;j<d;j++)a[j]=(x>>(9*j))&511;return a;}
 U walk(A a){
  std::vector<Q> q{pack(a)};seen[encode(a)]=1;
  for(U i=0;i<q.size();i++){
   A b=unpack(q[i]);
   for(auto &g:gen){
    A c{};for(U j=0;j<d;j++)c[j]=g[b[j]];
    c=canon(c,d);
    U k=encode(c);if(!seen[k]){seen[k]=1;q.push_back(pack(c));}
   }
  }
  return q.size();
 }
};
struct Tally{
 Q spaces{},orbits{},full_margin{},legal{},obstructing{},max_legal{};
 void print(U d) const {std::cout<<d<<" spaces="<<spaces<<" orbits="<<orbits<<" full="<<full_margin
   <<" legal="<<legal<<" max_legal="<<max_legal<<" obstructing="<<obstructing<<'\n';}
};
bool dump=false;
void check(A a,U d,Tally &t){
 t.orbits++;
 if(dump){std::cout<<"orbit "<<d;for(U j=0;j<d;j++)std::cout<<" "<<a[j];std::cout<<"\n";}
 bool ms[2]={true,true};
 for(U i=0;i<2;i++)for(U z=1;z<8;z++){
  U mask=i?((z&1)|((z&2)<<2)|((z&4)<<4)):z;
  bool vanish=true;
  for(U j=0;j<d;j++)for(U k=0;k<3;k++){
   U m=i?mask<<k:mask<<(3*k);
   vanish&=!parity(a[j]&m);
  }
  ms[i]&=!vanish;
 }
 if(!ms[0]||!ms[1])return;
 t.full_margin++;
 std::array<U,512>M{};
 for(U z=1;z<(1u<<d);z++)M[z]=M[z&(z-1)]^a[std::countr_zero(z)];
 std::array<X,82> J{};std::array<bool,82> H{};
 bool ob=false;U legal=0;
 for(U x=1;x<8;x++)for(U y=1;y<8;y++){
  U xy=0,xpos=(x&1)|((x&2)<<2)|((x&4)<<4);
  for(U j=0;j<3;j++)if(x>>j&1)xy|=y<<(3*j);
  bool ok=true;A pc{};for(U j=0;j<d;j++){pc[j]=std::popcount(a[j]&xy);ok&=!(pc[j]&1);}
  if(!ok)continue;
  for(U z=1;z<(1u<<d);z++){
   bool allow=true;
   for(U j=0;j<3;j++)allow&=!parity(M[z]&(xpos<<j))&&!parity(M[z]&(y<<(3*j)));
   if(!allow)continue;
   legal++; U s=0;X v=0;
   for(U zz=z;zz;zz&=zz-1){
    U j=std::countr_zero(zz);v|=X(xy)<<(9*j);s+=pc[j];
   }
   assert(!(s&1));bool h=s&2;
   while(v){U j=high(v);if(!J[j]){J[j]=v;H[j]=h;h=false;break;}v^=J[j];h^=H[j];}
   ob|=h;
  }
 }
 t.legal+=legal;t.max_legal=std::max<Q>(t.max_legal,legal);
 if(ob){
  t.obstructing++;
  std::cout<<"witness "<<d<<":";
  for(U j=0;j<d;j++) std::cout<<" "<<a[j];
  std::cout<<" legal="<<legal<<"\n";
 }
}
int main(int argc,char **argv){
 U d=argc>1?std::stoul(argv[1]):4;
 assert(d>=1&&d<=4);
 Chart C(d);Tally S,T; dump=(argc>2);
 for(U p=0;p<512;p++)if(std::popcount(p)==d){
  A a{};for(U q=p,j=0;q;q&=q-1,j++)a[j]=q&-q;
  auto go=[&](auto &self,U j)->void{
   if(j==d){
    if(C.seen[C.encode(a)])return;
    U n=C.walk(a); S.spaces+=n;T.spaces+=n;
    check(a,d,S); check(Chart::dual(a,d),9-d,T);
    return;
   }
   U pivot=1u<<std::countr_zero(a[j]),mask=C.free[p][j];
   for(U x=mask;;x=(x-1)&mask){
    a[j]=pivot|x;self(self,j+1);if(!x)break;
   }
   a[j]=pivot;
  };
  go(go,0);
 }
 assert(S.spaces==C.seen.size()&&std::count(C.seen.begin(),C.seen.end(),char(1))==C.seen.size());
 S.print(d);T.print(9-d);
}
