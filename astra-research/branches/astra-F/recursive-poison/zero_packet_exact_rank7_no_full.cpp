#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using U=unsigned;
using Q=uint64_t;
using X=__uint128_t;
U lo(X x){assert(x);return Q(x)?std::countr_zero(Q(x)):64+std::countr_zero(Q(x>>64));}
U hi(Q x){return 63-std::countl_zero(x);}
U p2(U b){return std::popcount(b)&1;}
struct Hash { std::size_t operator()(X x) const {
 auto f=[](Q z){z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;return z^(z>>31);};
 return f(Q(x))^std::rotl(f(Q(x>>64)),23);
}};
struct Space{
 X K{},E{};U d{};
 std::array<unsigned char,128> coords{},half{};
 std::array<X,128> comp{};
 std::array<U,7>B{};
};
struct Trial {
 const U a,b,c;const bool quit;
 std::vector<std::array<unsigned char,128>> P;
 std::array<std::vector<U>,8> lookup;
 std::unordered_map<X,U,Hash> I;
 std::vector<Space>S;
 U chartA=0;
 Q charts=0,legal=0,ob=0;
 U epoch=0;
 std::array<U,216>seen{};
 std::array<std::array<Q,4>,216> pivot{};
 std::array<bool,216>val{};
 Trial(U a,U b,U c,bool q):a(a),b(b),c(c),quit(q){
  assert(3<=a&&a<=b&&b<=c&&c<=6&&b>=4);
  std::array<U,7>R{0,1,2,3,4,5,6};
  do{
   std::array<unsigned char,128> F{};
   for(U x=1;x<128;x++)F[x]=F[x&(x-1)]^(1u<<R[std::countr_zero(x)]);
   P.push_back(F);
  }while(std::next_permutation(R.begin(),R.end()));
  assert(P.size()==5040);
  for(U pm=0;pm<128;pm++){
   U r=std::popcount(pm),d=7-r;
   if(d<3||d>6||(d!=a&&d!=b&&d!=c))continue;
   std::array<U,4>B{};
   auto gen=[&](auto &self,U pp,U j)->void{
    if(!pp){
     X K=1;
     for(U i=0;i<r;i++){X H=K;for(;H;H&=H-1)K|=X(1)<<(lo(H)^B[i]);}
     for(U i=0;i<7;i++)if(K>>(1u<<i)&1)return;
     add(K,d,B);return;
    }
    U p=std::countr_zero(pp),allowed=(127^pm)&~((1u<<(p+1))-1);
    for(U t=allowed;;t=(t-1)&allowed){
     B[j]=(1u<<p)|t;self(self,pp&(pp-1),j+1);if(!t)break;
    }
   };
   gen(gen,pm,0);
  }
  std::cerr<<"codes";for(U d=3;d<=6;d++)std::cerr<<' '<<d<<':'<<lookup[d].size();
  std::cerr<<"\n";
 }
 void add(X K,U d,const std::array<U,4>&R){
  Space u{};u.K=K;u.d=d;
  U p=0;for(U i=0;i<7-d;i++)p|=1u<<std::countr_zero(R[i]);
  U k=0;
  for(U j=0;j<7;j++)if(!(p>>j&1)){
   U x=1u<<j;
   for(U i=0;i<7-d;i++)if(R[i]>>j&1)x|=1u<<std::countr_zero(R[i]);
   u.B[k++]=x;
  }
  assert(k==d);
  std::array<U,128> f{},h{};
  for(U v=1;v<(1u<<d);v++){
   U old=v&(v-1),q=u.B[std::countr_zero(v)];
   f[v]=f[old]^q;h[v]=h[old]^(f[old]&q);
   u.coords[f[v]]=v;u.half[f[v]]=h[v];u.E|=X(1)<<f[v];
  }
  for(U x=0;x<128;x++)for(U y=0;y<128;y++)if(K>>(x&y)&1)u.comp[x]|=X(1)<<y;
  const U ind=S.size();
  assert(I.emplace(K,ind).second);lookup[d].push_back(ind);S.push_back(u);
 }
 X apply(X K,U p) const {
  X u=0;
  for(;K;K&=K-1)u|=X(1)<<P[p][lo(K)];
  return u;
 }
 bool put(U x,U y,U z,bool h){
  std::array<Q,4> v{};
  for(U i=x;i;i&=i-1)for(U j=y;j;j&=j-1){
   U k=c*(b*std::countr_zero(i)+std::countr_zero(j)),s=k&63,t=k>>6;
   v[t]|=Q(z)<<s;
   if(s+c>64){assert(t+1<4);v[t+1]|=Q(z)>>(64-s);}
  }
  for(int j=(a*b*c-1)/64;j>=0;j--)while(v[j]){
   U k=64*j+hi(v[j]);assert(k<216);
   if(seen[k]!=epoch){seen[k]=epoch;pivot[k]=v;val[k]=h;return false;}
   for(int m=0;m<=j;m++)v[m]^=pivot[k][m];
   h^=val[k];
  }
  return h;
 }
 bool check(const Space&A,const Space&B,const Space&C){
  if(++epoch==0){seen.fill(0);epoch=1;}charts++;
  bool bad=false;
  for(X xx=A.E;xx;xx&=xx-1){
   U x=lo(xx);
   for(X yy=B.E&C.comp[x];yy;yy&=yy-1){
    U y=lo(yy),xy=x&y,hxy=(A.half[x]&y)^(B.half[y]&x);
    for(X zz=C.E&A.comp[y]&B.comp[x];zz;zz&=zz-1){
     legal++;U z=lo(zz),s=std::popcount(xy&z);
     assert(!(s&1));
     bad|=put(A.coords[x],B.coords[y],C.coords[z],((s/2)^p2((xy&C.half[z])^(hxy&z)))&1);
    }
   }
  }
  if(bad){
   ob++;std::cout<<"witness";
   for(auto *u:{&A,&B,&C}){
    std::cout<<" [";
    for(U k=0;k<u->d;k++)std::cout<<u->B[k]<<",";
    std::cout<<"]";
   }
   std::cout<<"\n"<<std::flush;
  }
  return bad;
 }
 void samples(U count){
  std::mt19937_64 rng(6207+100*a+10*b+c);
  for(U j=0;j<count;j++){
   U i=lookup[a][rng()%lookup[a].size()];
   U p=lookup[b][rng()%lookup[b].size()];
   U q=lookup[c][rng()%lookup[c].size()];
   Q old=legal;bool bad=check(S[i],S[p],S[q]);
   std::cout<<"sample "<<a<<' '<<b<<' '<<c<<' '<<legal-old<<' '<<bad;
   for(U x:{i,p,q})for(U t=0;t<S[x].d;t++)std::cout<<' '<<S[x].B[t];
   std::cout<<'\n';
  }
 }
 bool run(){
  U n=S.size();
  std::vector<char>sa(n);
  for(U A:lookup[a]){
   if(sa[A])continue;
   chartA++;std::vector<U>GA;
   for(U p=0;p<P.size();p++){
    U j=I.at(apply(S[A].K,p));
    sa[j]=1;if(j==A)GA.push_back(p);
   }
   std::vector<char>sb(n);
   for(U B:lookup[b]){
    if(sb[B])continue;
    std::vector<U>GB;
    for(U p:GA){
     U j=I.at(apply(S[B].K,p));
     sb[j]=1;if(j==B)GB.push_back(p);
    }
    if(GB.size()==1){
     assert(GB[0]==0);
     for(U C:lookup[c])if(check(S[A],S[B],S[C])&&quit)return false;
    }else{
     std::vector<char>sc(n);
     for(U C:lookup[c]){
      if(sc[C])continue;
      for(U p:GB)sc[I.at(apply(S[C].K,p))]=1;
      if(check(S[A],S[B],S[C])&&quit)return false;
     }
    }
   }
   std::cerr<<"A="<<chartA<<" stability="<<GA.size()<<" charts="<<charts<<" legal="<<legal<<" ob="<<ob<<'\n';
  }
  return true;
 }
};
int main(int argc,char **argv){
 assert(argc>=4);U a=std::stoul(argv[1]),b=std::stoul(argv[2]),c=std::stoul(argv[3]);
 bool sample=argc>4&&std::string(argv[4])=="sample";
 Trial T(a,b,c,argc>4&&!sample&&std::stoul(argv[4]));
 if(sample){T.samples(64);return 0;}
 bool complete=T.run();
 std::cout<<"summary "<<a<<b<<c<<" complete="<<complete<<" A="<<T.chartA<<" charts="<<T.charts<<" legal="<<T.legal<<" ob="<<T.ob<<"\n";
}
