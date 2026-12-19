#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <chrono>
using U=uint32_t;using V=uint64_t;using Z=__uint128_t;
struct A{
 std::array<V,4>B{};
 void flip(U j){B[j>>6]^=1ull<<(j&63);}
 int hi()const{for(int j=3;j>=0;j--)if(B[j])return 64*j+63-__builtin_clzll(B[j]);return -1;}
 bool at(U j)const{return (B[j>>6]>>(j&63))&1;}
 A&operator^=(A const&y){for(U j=0;j<4;j++)B[j]^=y.B[j];return *this;}
};
struct E{
 std::array<A,256> R{};U r=0;
 void add(A x){for(int j=x.hi();j>=0;j=x.hi())if(R[j].at(j))x^=R[j];else{R[j]=x;r++;return;}}
 A rem(A x)const{for(int i=x.hi();i>=0;i--)if(x.at(i)&&R[i].at(i))x^=R[i];return x;}
};
int hi(Z x){V h=x>>64;return h?127-__builtin_clzll(h):63-__builtin_clzll(V(x));}
struct EP{
 std::array<Z,128> R{};U r=0;
 void add(Z x){while(x){U j=hi(x);if(R[j])x^=R[j];else{R[j]=x;r++;return;}}}
 Z rem(Z x)const{for(int i=x?hi(x):-1;i>=0;i--)if((x>>i&1)&&R[i])x^=R[i];return x;}
};
struct EU{
 std::array<U,24> R{};U n=0;
 void add(U z){while(z){U h=31-__builtin_clz(z);if(R[h])z^=R[h];else{R[h]=z;n++;return;}}}
 std::vector<U> ker(U d)const{
  std::vector<U>L{0};
  for(U j=0;j<d;j++)if(!R[j]){
   U v=1u<<j;
   for(U h=j+1;h<d;h++)if(R[h]&&(__builtin_popcount(v&R[h])&1))v^=1u<<h;
   U n=L.size();for(U k=0;k<n;k++)L.push_back(L[k]^v);
  }
  return L;
 }
};
using Key=std::array<V,2>;
Key pair(V a,V b){
 if(a<b)std::swap(a,b);
 if(a==b)return {a,0};
 b=std::min(b,a^b);a=std::min(a,a^b);
 if(a<b)std::swap(a,b);
 return {a,b};
}
unsigned pc(U u){return __builtin_popcount(u);}
Z dyad(U q,U x,U d){Z z=0;for(U u=q;u;u&=u-1)z|=Z(x)<<(d*__builtin_ctz(u));return z;}
struct Spec{U cs,a,b,p,r,s;std::vector<std::array<U,3>>T;};
std::vector<std::array<EU,16>> run(Spec C,U flip){
 if(flip){std::swap(C.a,C.b);C.p=3-C.p;for(auto&t:C.T)std::swap(t[0],t[2]);}
 U da=C.a,db=C.b;
 std::vector<U>I,J;std::array<int,16>IJ;IJ.fill(-1);
 for(U q=0;q<16;q++){if(pc(q)==C.p)I.push_back(q);if(pc(q)==C.p+1){IJ[q]=J.size();J.push_back(q);}}
 std::vector<A>F(I.size()*da);std::vector<Z>Tar(da);
 for(auto t:C.T){
  for(U a=t[0];a;a&=a-1)Tar[__builtin_ctz(a)]^=dyad(t[1],t[2],db);
  for(U i=0;i<I.size();i++)for(U s=t[1]&~I[i];s;s&=s-1){
   U j=IJ[I[i]|(s&-s)];for(U a=t[0];a;a&=a-1)for(U z=t[2];z;z&=z-1)
    F[i*da+__builtin_ctz(a)].flip(j*db+__builtin_ctz(z));
  }
 }
 E G;for(auto x:F)G.add(x);assert(G.r==C.r);
 U d=J.size()*db;assert(d>=C.r&&d-C.r<=60);
 auto reduce=[&](A x){A y=G.rem(x);V z=0;U k=0;for(U i=0;i<d;i++)if(!G.R[i].at(i)){if(y.at(i))z|=1ull<<k;k++;}return z;};
 std::map<Key,std::map<U,EU>> D;std::array<V,3>counts{};
 for(U b=1;b<16;b++){
  std::array<U,6>D0{};std::array<U,3>W{};U n=0;
  for(U q:I){
   U z=0;for(U s=b&~q;s;s&=s-1)z|=1u<<IJ[q|(s&-s)];
   for(U j=0;j<6;j++)if(z>>j&1){if(D0[j])z^=D0[j];else{D0[j]=z;W[n++]=q;break;}}
  }
  assert(n==3);std::array<std::array<V,24>,3>L{};
  for(U i=0;i<3;i++)for(U u=0;u<db;u++){
   A z;for(U s=b&~W[i];s;s&=s-1)z.flip(db*IJ[W[i]|(s&-s)]+u);L[i][u]=reduce(z);
  }
  std::array<std::array<U,64>,8> M{};
  for(U q=1;q<8;q++)for(U u=0;u<db;u++){
   V z=0;for(U j=0;j<3;j++)if(q>>j&1)z^=L[j][u];
   for(V x=z;x;x&=x-1)M[q][__builtin_ctzll(x)]|=1u<<u;
  }
  std::vector<uint8_t>Seen(1u<<db,0);
  auto put=[&](std::initializer_list<U> seq){
   EU P;for(U j:seq)for(U u:M[j])P.add(u);
   auto K=P.ker(db);
   for(U x:K){
    if(!x||Seen[x])continue;Seen[x]=1;
    Key B{};
    for(U q=0;q<3;q++){
     V z=0;for(U v=x;v;v&=v-1)z^=L[q][__builtin_ctz(v)];
     if(z){if(!B[0])B={z,0};else if(!B[1])B=pair(B[0],z);else if(z!=B[0]&&z!=B[1]&&z!=(B[0]^B[1]))assert(false);}
    }
    U r=(B[0]!=0)+(B[1]!=0);assert(r<=C.s);counts[r]++;D[B][b].add(x);
   }
  };
  if(C.s==0)put({1,2,4});
  else if(C.s==1){for(U a=1;a<8;a++)for(U b=a+1;b<8;b++)if((a^b)>b)put({a,b});}
  else {assert(C.s==2);for(U q=1;q<8;q++)put({q});}
 }
 std::array<std::set<Key>,3>Pool;Pool[0].insert({0,0});std::vector<V>Lines;
 for(auto &[x,Q]:D)if(x[0]){
  U r=x[1]?2:1;Pool[r].insert(x);if(r==1)Lines.push_back(x[0]);
 }
 if(C.s>=2)for(U i=0;i<Lines.size();i++)for(U j=i+1;j<Lines.size();j++)Pool[2].insert(pair(Lines[i],Lines[j]));
 std::vector<std::array<EU,16>> Out;
 for(U r=0;r<=C.s;r++){
  U passes=0;
  for(auto q:Pool[r]){
   std::array<EU,16> P{};EP F;
   std::set<Key>S={{0,0},q};
   if(r==2){S.insert({q[0],0});S.insert({q[1],0});S.insert({q[0]^q[1],0});}
   for(auto x:S){
    auto it=D.find(x);if(it==D.end())continue;
    for(auto &[b,U]:it->second)for(auto x:U.R)if(x){F.add(dyad(b,x,db));P[b].add(x);}
   }
   bool ok=true;for(Z t:Tar)if(F.rem(t)){ok=false;break;}
   if(!ok)continue;
   ++passes;std::cout<<"PROFILE "<<C.cs<<" "<<flip<<" "<<r<<" "<<q[0]<<" "<<q[1];
   // A compact row basis, indexed by the actual compressed factor.
   for(U b=1;b<16;b++){std::cout<<" "<<P[b].n;for(U x:P[b].R)if(x)std::cout<<" "<<x;}
   std::cout<<"\n";
  }
  std::cout<<"SIDE "<<C.cs<<" "<<flip<<" "<<r<<" "<<Pool[r].size()<<" "<<passes<<" "<<counts[r]<<"\n"<<std::flush;
 }
 return Out;
}
int main(){
 U n;std::cin>>n;
 for(U i=0;i<n;i++){
  Spec C;U N;std::cin>>C.cs>>C.a>>C.b>>C.p>>C.r>>C.s>>N;C.T.resize(N);for(auto&t:C.T)for(auto&u:t)std::cin>>u;
  run(C,0);run(C,1);
 }
}
