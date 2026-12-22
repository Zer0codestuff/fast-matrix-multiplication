#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
using U=unsigned;
using Q=uint64_t;
struct Map{ uint16_t l,r;};
U px(U s){return std::popcount(s)&1;}
U row(U M,U i){return (M>>(4*i))&15;}
U sel(U M,U x){
 U s=0;for(;x;x&=x-1)s^=row(M,std::countr_zero(x));return s;
}
U mm(U L,U M){
 U t=0;for(U i=0;i<4;i++)t|=sel(M,row(L,i))<<(4*i);return t;
}
U tran(U x){U z=0;for(U i=0;i<4;i++)for(U j=0;j<4;j++)z|=((x>>(4*i+j))&1)<<(4*j+i);return z;}
U rank(U m){
 U b[4]{},n=0;
 for(U i=0;i<4;i++){
  U x=row(m,i);while(x){U j=std::countr_zero(x);if(!b[j]){b[j]=x;n++;break;}x^=b[j];}
 }
 return n;
}
U Id(U n){U q=0;for(U i=0;i<n;i++)q|=1u<<(5*i);return q;}
U act(Map A,U M){return mm(A.l,mm(M,A.r));}
std::vector<U> gl(U n){
 std::vector<U> g;
 auto f=[&](auto &self,U x,U i)->void{
  if(i==n){if(rank(x)==n)g.push_back(x);return;}
  for(U j=1;j<(1u<<n);j++)self(self,x|(j<<(4*i)),i+1);
 };
 f(f,0,0);return g;
}
std::vector<Map> sym(U k){
 std::vector<Map> H;
 auto P=gl(k),S=gl(4-k);
 for(U A:P){
  U R=0;for(U q:P)if(mm(A,q)==Id(k)){R=q;break;}assert(R);
  for(U b=0;b<(1u<<(k*(4-k)));b++)for(U e=0;e<(1u<<(k*(4-k)));e++){
   U B=0,E=0;
   for(U i=0;i<k;i++)B|=((b>>(i*(4-k)))&((1u<<(4-k))-1))<<(k+4*i);
   for(U j=0;j<4-k;j++)E|=((e>>(j*k))&((1u<<k)-1))<<(4*(k+j));
   for(U D:S)for(U F:S)H.push_back({uint16_t(A|B|(D<<(5*k))),uint16_t(R|E|(F<<(5*k)))});
  }
 }
 assert(H.size()==(k==1?1806336:(k==2?55296:10752)));
 for(auto q:H)assert(act(q,Id(k))==Id(k));
 return H;
}
bool dump_audit=false;
struct Eval {
 std::array<unsigned char,65536> rr{};
 std::array<uint16_t,65536> le{},ri{};
 std::array<uint16_t,16> perp{};
 Q charts=0, screened=0, atoms=0, enough=0, ob=0;
 U max_atoms=0;
 Eval(){
  for(U x=0;x<16;x++)
   for(U y=1;y<16;y++)if(!px(x&y))perp[x]|=1u<<y;
  for(U x=0;x<65536;x++){
   rr[x]=rank(x);
   U y=tran(x);
   for(U t=1;t<16;t++){
    if(!sel(x,t))le[x]|=1u<<t;
    if(!sel(y,t))ri[x]|=1u<<t;
   }
   assert(std::popcount(le[x])==(1u<<(4-rr[x]))-1);
  }
 }
 bool pass(std::array<U,16>&M,U k){
  U total=0;
  for(U x=1;x<16;x++){
   const U r=rr[M[x]];
   if(r<k)return false;
   U n=(1u<<(4-r))-1;total+=n*n;
  }
  return total>=12;
 }
 void run(U a,U b,U c,U d,U k){
  charts++;
  std::array<U,16>M{0,a,b,a^b,c,a^c,b^c,a^b^c,d,a^d,b^d,a^b^d,c^d,a^c^d,b^c^d,a^b^c^d};
  if(!pass(M,k))return;
  screened++;
  U n=0;std::array<Q,2048> prod;std::array<bool,2048> bit;
  std::array<U,4>B{a,b,c,d};
  for(U x=1;x<16;x++)for(U yy=le[M[x]];yy;yy&=yy-1){
   U y=std::countr_zero(yy);
   U zs=ri[M[x]]&perp[sel(a,y)]&perp[sel(b,y)]&perp[sel(c,y)]&perp[sel(d,y)];
   for(;zs;zs&=zs-1){
    U z=std::countr_zero(zs);
    Q yz=0;
    for(U j=y;j;j&=j-1)yz|=Q(z)<<(4*std::countr_zero(j));
    Q v=0;U s=0;for(U i=x;i;i&=i-1){
     U p=std::countr_zero(i);v|=yz<<(16*p);s+=std::popcount(U(yz)&B[p]);
    }
    assert(!(s&1)&&n<2048);prod[n]=v;bit[n++]=(s/2)&1;
   }
  }
  atoms+=n;max_atoms=std::max(max_atoms,n);if(n<12)return;
  enough++;
  if(dump_audit&&(k==3||enough%4096==1))std::cout<<"audit "<<k<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<n<<std::endl;
  std::array<Q,64>E{};std::array<bool,64>H{};
  for(U i=0;i<n;i++){
   Q v=prod[i];bool z=bit[i];
   while(v){U j=63-std::countl_zero(v);if(!E[j]){E[j]=v;H[j]=z;z=false;break;}v^=E[j];z^=H[j];}
   if(z){ob++;std::cout<<"witness "<<a<<" "<<b<<" "<<c<<" "<<d<<" atoms="<<n<<std::endl;return;}
  }
 }
};
int main(int argc,char **argv){
 U k=argc>1?std::stoul(argv[1]):1;
 assert(k>=1&&k<=3);
 dump_audit=argc>2&&std::string(argv[2])=="audit";
 U budget=argc>2&&!dump_audit?std::stoul(argv[2]):0;
 Eval Q;auto H=sym(k);U a=Id(k);
 std::vector<char>B(65536);B[0]=B[a]=1;
 std::vector<U>D(65536);
 U flag=0;U pairs=0,triples=0,low=0;
 for(U b=1;b<65536;b++){
  if(B[b])continue;
  pairs++;
  std::vector<Map> G;
  for(Map X:H){U z=act(X,b);B[z]=B[z^a]=1;if(z==b||z==(b^a))G.push_back(X);}
  assert(!G.empty());
  if(std::min(Q.rr[b],Q.rr[b^a])<k)continue;
  std::vector<char>C(65536);C[0]=C[a]=C[b]=C[a^b]=1;
  for(U c=1;c<65536;c++){
   if(C[c])continue;
   std::vector<Map> J;
   for(Map X:G){
    U z=act(X,c);C[z]=C[z^a]=C[z^b]=C[z^a^b]=1;
    U w=z^c;if(w==0||w==a||w==b||w==(a^b))J.push_back(X);
   }
   triples++;
   if(std::min({Q.rr[c],Q.rr[c^a],Q.rr[c^b],Q.rr[c^a^b]})<k){low++;continue;}
   ++flag;assert(flag);
   const std::array<U,8>T{0,a,b,a^b,c,a^c,b^c,a^b^c};
   for(U v:T)D[v]=flag;
   for(U d=1;d<65536;d++){
    if(D[d]==flag)continue;
    for(Map X:J){U z=act(X,d);for(U v:T)D[z^v]=flag;}
    Q.run(a,b,c,d,k);
   }
  }
  std::cerr<<"k="<<k<<" pairs="<<pairs<<" triples="<<triples<<" pass_min="<<flag
           <<" charts="<<Q.charts<<" screened="<<Q.screened<<" enough="<<Q.enough<<" max_atoms="<<Q.max_atoms<<" ob="<<Q.ob<<std::endl;
  if((budget&&pairs>=budget)||Q.ob)break;
 }
 bool done=(!budget&&!Q.ob);
 std::cout<<"slice_rank="<<k<<" complete="<<done<<" stabilizer="<<H.size()<<" pairs="<<pairs<<" triples="<<triples<<" low="<<low
          <<" charts="<<Q.charts<<" screened="<<Q.screened<<" atoms="<<Q.atoms<<" enough="<<Q.enough<<" max_atoms="<<Q.max_atoms<<" ob="<<Q.ob<<std::endl;
}
