#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <chrono>
using U=uint32_t;using Z=uint64_t;
struct A{
 std::array<Z,5>B{};
 void flip(U j){B[j>>6]^=1ull<<(j&63);}
 int hi()const{for(int j=4;j>=0;j--)if(B[j])return 64*j+63-__builtin_clzll(B[j]);return -1;}
 bool at(U j)const{return (B[j>>6]>>(j&63))&1;}
 A&operator^=(A const&y){for(U j=0;j<5;j++)B[j]^=y.B[j];return *this;}
};
struct E{
 std::array<A,320> R{};U r=0;
 void add(A x){for(int j=x.hi();j>=0;j=x.hi())if(R[j].at(j))x^=R[j];else{R[j]=x;r++;return;}}
 A rem(A x)const{for(int i=x.hi();i>=0;i--)if(x.at(i)&&R[i].at(i))x^=R[i];return x;}
};
unsigned pc(U u){return __builtin_popcount(u);}
struct Triple{U a,b,c;};
struct Perm{std::array<U,4>f{},iv{};};
std::vector<Perm> perms(){std::array<U,4>P{0,1,2,3};std::vector<Perm>R;do{Perm Q;Q.f=P;for(U i=0;i<4;i++)Q.iv[P[i]]=i;R.push_back(Q);}while(std::next_permutation(P.begin(),P.end()));return R;}
U color(U b,std::array<U,5>const&P){U q=0;for(U i=0;i<5;i++)q|=(pc(b&P[i])&1)<<i;return q;}
U mapb(U b,Perm const&P){
 U w=0;for(U i=0;i<4;i++)w|=((b>>(4*i))&15)<<(4*P.f[i]);return w;
}
U mapc(U x,Perm const&P){
 std::array<U,4>S{x&63,(x>>6)&63,(x>>12)&63,0};
 U t=S[P.iv[3]];return (S[P.iv[0]]^t)|((S[P.iv[1]]^t)<<6)|((S[P.iv[2]]^t)<<12);
}
A pair(U b,U x){
 A z;for(U v=b;v;v&=v-1)for(U w=x;w;w&=w-1)z.flip(18*__builtin_ctz(v)+__builtin_ctz(w));return z;
}
int main(int argc,char**argv){
 U ns;std::cin>>ns;auto PP=perms();std::vector<U> I,J;
 std::array<int,32> IJ;IJ.fill(-1);for(U q=0;q<32;q++){if(pc(q)==2)I.push_back(q);if(pc(q)==3){IJ[q]=J.size();J.push_back(q);}}
 std::vector<std::vector<U>> CP(PP.size(),std::vector<U>(1u<<18));
 for(U i=0;i<PP.size();i++)for(U x=0;x<CP[i].size();x++)CP[i][x]=mapc(x,PP[i]);
 std::vector<U> IP(PP.size(),-1u);for(U i=0;i<PP.size();i++)for(U j=0;j<PP.size();j++)if(PP[i].iv==PP[j].f)IP[i]=j;
 for(U k=0;k<ns;k++){
  U cs,n;std::array<U,5>P;std::cin>>cs>>n;for(U&v:P)std::cin>>v;std::vector<Triple>T(n);for(auto&t:T)std::cin>>t.a>>t.b>>t.c;
  std::array<A,200>F{};
  for(auto t:T){U b=color(t.b,P);
   for(U q=0;q<10;q++)for(U v=b&~I[q];v;v&=v-1){
    U r=IJ[I[q]|(v&-v)];assert(r<10);
    for(U u=t.a;u;u&=u-1)for(U w=t.c;w;w&=w-1)
     F[q*20+__builtin_ctz(u)].flip(r*18+__builtin_ctz(w));
   }
  }
  E G;for(auto x:F)G.add(x);assert(G.r==156);
  std::vector<std::vector<U>> Allowed(32);
  std::vector<std::vector<uint8_t>> Has(32,std::vector<uint8_t>(1u<<18,0));
  std::array<U,4> H{};
  for(U b=1;b<32;b++){
   std::array<std::array<A,18>,10>R{};
   for(U q=0;q<10;q++)for(U x=0;x<18;x++){
    A z;for(U u=b&~I[q];u;u&=u-1)z.flip(18*IJ[I[q]|(u&-u)]+x);
    R[q][x]=G.rem(z);
   }
   std::array<A,10>C{};
   for(U v=1;v<(1u<<18);v++){
    U j=__builtin_ctz(v),x=v^(v>>1);
    std::array<A,2> B{};std::array<U,2>P{};U r=0;
    for(U i=0;i<10;i++)C[i]^=R[i][j];
    for(A c:C){
     for(U i=0;i<r;i++)if(c.at(P[i]))c^=B[i];
     int h=c.hi();if(h<0)continue;
     if(r==0){r++;break;}
     P[r]=h;B[r++]=c;
    }
    H[r]++;if(r==0){Has[b][x]=1;Allowed[b].push_back(x);}
   }
  }
  std::cout<<"LOCAL "<<cs<<" "<<G.r;for(U h:H)std::cout<<" "<<h;std::cout<<"\n"<<std::flush;
  E B,Local;for(auto t:T)Local.add(pair(t.b,t.c));
  std::vector<std::pair<U,U>> L;
  Z nM=0,nTest=0;U qMax=0,nUnder=0,nUn=0,maxPer=0;
  std::array<Z,25> survivors{};
  for(U b=1;b<(1u<<16);b++){
   std::vector<std::pair<U,U>> O;
   for(U j=0;j<PP.size();j++){
    U p=color(mapb(b,PP[j]),P);
    if(p)O.push_back({Allowed[p].size(),j});
   }
   if(O.empty()){nUn++;continue;}
   std::sort(O.begin(),O.end());
   std::vector<U> Col(O.size());for(U k=0;k<O.size();k++)Col[k]=color(mapb(b,PP[O[k].second]),P);
   U good=0;
   for(U y:Allowed[Col[0]]){
    U x=CP[IP[O[0].second]][y];
    nTest++;survivors[0]++;
    bool ok=true;
    for(U k=1;k<O.size();k++){
     if(!Has[Col[k]][CP[O[k].second][x]]){ok=false;break;}
     survivors[k]++;
    }
    if(!ok)continue;
    auto Q=pair(b,x);B.add(Q);nM++;good++;
    if(Local.rem(Q).hi()>=0)nUnder++;
    L.emplace_back(b,x);
   }
   maxPer=std::max(maxPer,good);
  }
  std::cout<<"JOIN "<<cs<<" "<<nTest<<" "<<nM<<" "<<B.r<<" "<<Local.r<<" "<<nUnder<<" "<<nUn<<" "<<maxPer<<"\n";
  for(U j=0;j<24;j++)std::cout<<"STEP "<<cs<<" "<<j<<" "<<survivors[j]<<"\n";
  U miss=0;std::array<A,20>F2{};for(auto t:T)for(U a=t.a;a;a&=a-1)F2[__builtin_ctz(a)]^=pair(t.b,t.c);
  for(A z:F2)miss+=(B.rem(z).hi()>=0);
  std::cout<<"TARGET "<<cs<<" "<<miss<<"\n"<<std::flush;
  if(nM<=100000)for(auto [b,x]:L)std::cout<<"ATOM "<<cs<<" "<<b<<" "<<x<<"\n";
 }
}
