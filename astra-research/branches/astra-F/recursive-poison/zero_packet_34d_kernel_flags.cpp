#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=unsigned;
using Q=uint64_t;
using X=__uint128_t;
U fl(X x){assert(x);return x>>64?127-std::countl_zero(Q(x>>64)):63-std::countl_zero(Q(x));}
U px(U x){return std::popcount(x)&1;}
U cp(U x,U y){U m=0;for(U u=x;u;u&=u-1)m|=y<<(4*std::countr_zero(u));return m;}
template<typename F>
void spaces(U d,U r,F emit){
 assert(d<=7&&r<=6);
 std::array<U,7>B{};
 for(U P=0;P<(1u<<d);P++)if(std::popcount(P)==r){
  auto rec=[&](auto &self,U p,U j)->void{
   if(!p){emit(B,r);return;}
   U t=p&-p,mask=((1u<<d)-1)^P;
   mask&=~(t*2-1);
   for(U s=mask;;s=(s-1)&mask){
    B[j]=s|t;self(self,p^t,j+1);if(!s)break;
   }
  };
  rec(rec,P,0);
 }
}
struct Lin{
 std::array<U,12>B{};U r=0;
 void add(U u){
  while(u){U j=std::countr_zero(u);if(!B[j]){B[j]=u;++r;break;}u^=B[j];}
 }
 U red(U u)const{
  for(U i=0;i<12;i++)if((u>>i&1)&&B[i])u^=B[i];
  return u;
 }
 std::array<U,12> annihilator()const{
  Lin H;
  H.B=B;
  for(int j=11;j>=0;j--)if(H.B[j])for(int i=0;i<j;i++)if(H.B[i]>>j&1)H.B[i]^=H.B[j];
  std::array<U,12>M{};U n=0;
  for(U j=0;j<12;j++)if(!H.B[j]){
    U v=1u<<j;
    for(U i=0;i<12;i++)if(H.B[i]>>j&1)v|=1u<<i;
    for(U u:B)assert(!px(u&v));
    M[n++]=v;
  }
  assert(n==12-r);return M;
 }
};
struct Solve{
 U d;bool dump;
 Q ext{},same{},cap{},raw_cap{},atoms{},effective_cap{},ob{};
 U maxatoms=0,max_effective=0;
 void test(const Lin &K,const std::array<U,7>&F,const std::array<U,3>&V){
  ext++;
  std::array<U,8>T{};
  for(U x=1;x<8;x++)for(U y=1;y<16;y++)if(!K.red(cp(x,y)))T[x]|=1u<<y;
  if(T[1]!=F[0]||T[2]!=F[1]||T[4]!=F[2])return;
  same++;
  U m=0;
  for(U x=1;x<8;x++){
   U j=31-std::countl_zero(x),n=std::popcount(T[x]);assert(!((n+1)&n));
   if(n>(1u<<V[j])-1)return;
   m+=n;
  }
  raw_cap+=m;
  if(m<12)return;
  cap++;
  auto M=K.annihilator();
  std::array<U,64>B{};
  for(U z=1;z<(1u<<d);z++)B[z]=B[z&(z-1)]^M[std::countr_zero(z)];
  U cg=0,count=0;
  std::vector<std::pair<X,bool>> E;
  for(U x=1;x<8;x++)for(U yy=T[x];yy;yy&=yy-1){
   U y=std::countr_zero(yy),w=cp(x,y);bool hit=false;
   for(U z=1;z<(1u<<d);z++){
    U v=B[z];bool ok=true;
    for(U i=0;i<3;i++)ok&=!px(v&cp(1u<<i,y));
    for(U j=0;j<4;j++)ok&=!px(v&cp(x,1u<<j));
    if(!ok)continue;
    hit=true;count++;X pr=0;U h=0;
    for(U zz=z;zz;zz&=zz-1){
     U k=std::countr_zero(zz);pr|=X(w)<<(12*k);h+=std::popcount(M[k]&w);
    }
    assert(!(h&1));E.push_back({pr,bool((h/2)&1)});
   }
   cg+=hit;
  }
  atoms+=count;maxatoms=std::max(maxatoms,count);max_effective=std::max(max_effective,cg);
  if(dump){
   std::cout<<"chart "<<d<<' '<<m<<' '<<cg<<' '<<count;
   for(U k=0;k<d;k++)std::cout<<' '<<M[k];
   std::cout<<'\n';
  }
  if(cg<12)return;
  effective_cap++;
  std::array<X,72> R{};std::array<bool,72> H{};
  for(auto [v,t]:E){
   while(v){U p=fl(v);if(!R[p]){R[p]=v;H[p]=t;t=false;break;}v^=R[p];t^=H[p];}
   if(t){
    ob++;std::cout<<"witness "<<d<<' '<<cg<<' '<<count;
    for(U k=0;k<d;k++)std::cout<<' '<<M[k];std::cout<<'\n';
    return;
   }
  }
 }
 void run(){
  U r=12-d;assert(r>=6&&r<=7);
  for(U u=2;u<=3;u++)for(U v=1;v<=u;v++)for(U w=1;w<=v;w++){
   U h=u+v+w;if(h>r||(1u<<u)+2*(1u<<v)+4*(1u<<w)<19)continue;
   for(U i=(u+v>4?u+v-4:0);i<=v;i++){
    spaces(4,w,[&](const std::array<U,7>&V3,U nw){
     assert(nw==w);Lin H;std::array<U,8> F{};
     for(U j=0;j<u;j++)H.add(1u<<j);
     for(U j=0;j<v;j++)H.add(1u<<(4+(j<i?j:u+j-i)));
     for(U j=0;j<w;j++)H.add(V3[j]<<8);
     assert(H.r==h);
     for(U x:{1u,2u,4u})for(U y=1;y<16;y++)if(!H.red(cp(x,y)))F[x]|=1u<<y;
     std::array<U,7> basis{};U t=0;
     for(U j=0;j<12;j++)if(!H.B[j])basis[t++]=1u<<j;
     assert(t==12-h); // at least five d.o.f. forced into K by the capacity condition.
     spaces(t,r-h,[&](const std::array<U,7>&S,U ns){
      Lin K=H;
      for(U j=0;j<ns;j++){
       U x=0;for(U q=S[j];q;q&=q-1)x^=basis[std::countr_zero(q)];
       K.add(x);
      }
      assert(K.r==r);test(K,{F[1],F[2],F[4],0,0,0,0},{u,v,w});
     });
    });
   }
  }
  std::cout<<"d="<<d<<" extensions="<<ext<<" same_pivots="<<same<<" raw_capacity="<<raw_cap<<" retained_capacity="<<cap
           <<" atoms="<<atoms<<" max_atoms="<<maxatoms<<" effective_capacity="<<effective_cap<<" max_effective="<<max_effective<<" ob="<<ob<<"\n";
 }
};
int main(int argc,char**argv){
 assert(argc>=2);U d=std::stoul(argv[1]);Solve S{d,argc>2};S.run();
}
