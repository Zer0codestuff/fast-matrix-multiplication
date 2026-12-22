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
 assert(H.size()==(k==1?1806336:55296));
 for(auto q:H)assert(act(q,Id(k))==Id(k));
 return H;
}
bool export_charts=false;
struct Solve {
 Q charts=0,atoms=0,ob=0;U max_atoms=0,max_atoms_after_circuit_floor=0;
 std::array<Q,48> P{};
 std::array<bool,48> h{};
 void run(U a,U b,U c){
  charts++;std::array<U,8>M{0,a,b,a^b,c,a^c,b^c,a^b^c};
  U upper=0;for(U i=1;i<8;i++){U k=rank(M[i]);assert(k);U n=(1u<<(4-k))-1;upper+=n*n;}
  if(upper<12)return;
  if(export_charts)std::cout<<"chart "<<a<<" "<<b<<" "<<c<<"\n";
  P.fill(0);h.fill(false);U count=0;bool bad=false;
  for(U x=1;x<8;x++){
   U L=M[x],R=tran(L);
   for(U y=1;y<16;y++){
    if(sel(L,y))continue;
    std::array<U,3> q{sel(a,y),sel(b,y),sel(c,y)};
    // y is the B-side left kernel, z the C-side right kernel.
    for(U z=1;z<16;z++){
     if(sel(R,z)||(px(q[0]&z)|px(q[1]&z)|px(q[2]&z)))continue;
     count++;Q yz=0;
     for(U j=y;j;j&=j-1)yz|=Q(z)<<(4*std::countr_zero(j));
     Q qv=0;U s=0;
     for(U w=x;w;w&=w-1){
      U i=std::countr_zero(w);U m=i==0?a:(i==1?b:c);
      qv|=yz<<(16*i); s+=std::popcount(U(yz)&m);
     }
     assert(!(s&1));bool t=(s/2)&1;
     while(qv){
      U i=63-std::countl_zero(qv);if(!P[i]){P[i]=qv;h[i]=t;t=false;break;}qv^=P[i];t^=h[i];
     }
     bad|=t;
    }
   }
  }
  atoms+=count;max_atoms=std::max(max_atoms,count);
  if(count>=12)max_atoms_after_circuit_floor++;
  if(bad){ob++;std::cout<<"witness "<<a<<" "<<b<<" "<<c<<" compatible="<<count<<"\n";}
 }
};
int main(int argc,char**argv){
 U k=argc>1?std::stoul(argv[1]):2;
 assert(k==1||k==2);
 export_charts=argc>2;
 auto H=sym(k); U a=Id(k);std::vector<char> B(65536);B[0]=B[a]=1;
 Solve Q;U pairs=0;
 for(U b=1;b<65536;b++){
  if(B[b])continue;
  pairs++;
  std::vector<Map> G;
  for(Map X:H){U z=act(X,b);B[z]=B[z^a]=1;if(z==b||z==(b^a))G.push_back(X);}
  assert(!G.empty());
  std::vector<char>C(65536);C[0]=C[a]=C[b]=C[a^b]=1;
  for(U c=1;c<65536;c++){
   if(C[c])continue;
   for(Map X:G){
    U z=act(X,c);C[z]=C[z^a]=C[z^b]=C[z^a^b]=1;
   }
   Q.run(a,b,c);
  }
  assert(std::count(C.begin(),C.end(),char(1))==65536);
 }
 assert(std::count(B.begin(),B.end(),char(1))==65536);
 std::cout<<"slice_rank="<<k<<" stabilizer="<<H.size()<<" pairs="<<pairs<<" charts="<<Q.charts<<" atoms="<<Q.atoms<<" enough="<<Q.max_atoms_after_circuit_floor<<" max_atoms="<<Q.max_atoms<<" ob="<<Q.ob<<"\n";
}
