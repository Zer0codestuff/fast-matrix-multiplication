#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <unordered_set>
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
using Key=std::array<V,4>;
struct Hash{size_t operator()(Key const&x)const{V h=0x9e3779b97f4a7c15ull;for(V u:x){h^=u+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);}return h;}};
U size(Key const&x){U r=0;for(V u:x)r+=(u!=0);return r;}
int hi1(V u){return 63-__builtin_clzll(u);}
Key canon(Key x){
 Key B{};U r=0;
 for(V u:x)if(u){
  for(U i=0;i<r;i++)if(u>>hi1(B[i])&1)u^=B[i];
  if(!u)continue;
  U i=r++;while(i&&hi1(B[i-1])<hi1(u)){B[i]=B[i-1];--i;}B[i]=u;
 }
 for(int j=int(r)-1;j>=0;j--)for(int k=0;k<j;k++)if((B[k]>>hi1(B[j]))&1)B[k]^=B[j];
 return B;
}
Key join(Key const&x, Key const&y){
 Key B=x;U r=size(B);
 for(V u:y)if(u){
  for(U i=0;i<r;i++)if(u>>hi1(B[i])&1)u^=B[i];
  if(!u)continue;
  if(r>=4)return {};
  U i=r++;while(i&&hi1(B[i-1])<hi1(u)){B[i]=B[i-1];--i;}B[i]=u;
 }
 for(int j=int(r)-1;j>=0;j--)for(int k=0;k<j;k++)if((B[k]>>hi1(B[j]))&1)B[k]^=B[j];
 return B;
}
std::vector<V> lines(Key const&G){
 U r=size(G);std::vector<V> L(1u<<r,0);
 for(U i=1;i<L.size();i++)L[i]=L[i&(i-1)]^G[__builtin_ctz(i)];
 return L;
}
std::vector<Key> subs(U k,U d){
 if(!d)return {Key{}};
 std::vector<Key>L;std::unordered_set<Key,Hash> Seen;
 auto go=[&](auto &&self,Key x,U j,U h)->void{
  if(h==d){if(size(x)==d&&Seen.insert(x).second)L.push_back(x);return;}
  for(U i=j;i<(1u<<k);i++){
   auto y=join(x,Key{i,0,0,0});if(size(y)==h+1)self(self,y,i+1,h+1);
  }
 };
 go(go,{},1,0);return L;
}
Key push(Key const&K,std::vector<V>const&L){return canon(Key{L[K[0]],L[K[1]],L[K[2]],L[K[3]]});}
struct Atom{U b,u;Z z;};
unsigned pc(U u){return __builtin_popcount(u);}
int main(int argc,char**argv){
 U ns;std::cin>>ns;U only=argc>1?atoi(argv[1]):23;unsigned seconds=argc>2?atoi(argv[2]):90;
 auto started=std::chrono::steady_clock::now();
 auto timeout=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count()>=seconds;};
 std::array<std::array<std::vector<Key>,5>,5> S;
 for(U k=0;k<=4;k++)for(U d=0;d<=k;d++)S[k][d]=subs(k,d);
 for(U r=0;r<ns;r++){
  U cs,a,b,p,expected,n;std::cin>>cs>>a>>b>>p>>expected>>n;
  std::vector<std::array<U,3>>T(n);for(auto&t:T)for(U&u:t)std::cin>>u;
  if(cs!=only)continue;
  if(a>b){std::swap(a,b);for(auto&t:T)std::swap(t[0],t[2]);}
  assert(a==18&&b==20&&p==2&&expected==156);
  std::vector<U> I,J;
  std::array<int,32> IJ;IJ.fill(-1);for(U q=0;q<32;q++){if(pc(q)==2)I.push_back(q);if(pc(q)==3){IJ[q]=J.size();J.push_back(q);}}
  std::array<A,180>F{};std::array<Z,18>Tar{};
  for(auto t:T){
   for(U q=0;q<10;q++)for(U w=t[1]&~I[q];w;w&=w-1){
    U r=IJ[I[q]|(w&-w)];
    for(U u=t[0];u;u&=u-1)for(U y=t[2];y;y&=y-1)F[q*18+__builtin_ctz(u)].flip(r*20+__builtin_ctz(y));
   }
   for(U u=t[0];u;u&=u-1)for(U w=t[1];w;w&=w-1)Tar[__builtin_ctz(u)]^=Z(t[2])<<(20*__builtin_ctz(w));
  }
  E G;for(auto u:F)G.add(u);assert(G.r==156);
  auto reduce=[&](A x){A y=G.rem(x);V z=0;U k=0;for(U i=0;i<200;i++)if(!G.R[i].at(i)){if(y.at(i))z|=1ull<<k;k++;}assert(k==44);return z;};
  std::unordered_map<Key,std::vector<Atom>,Hash>D;
  std::array<Z,6> H{};
  for(U w=1;w<32;w++){
   std::array<std::array<V,20>,10>L{};
   for(U q=0;q<10;q++)for(U u=0;u<20;u++){
    A z;for(U y=w&~I[q];y;y&=y-1)z.flip(20*IJ[I[q]|(y&-y)]+u);L[q][u]=reduce(z);
   }
   // The six independent literal wedge columns suffice for every u.
   std::array<U,10> W{};std::vector<U> Seq;
   for(U q=0;q<10;q++){
    U z=0;for(U y=w&~I[q];y;y&=y-1)z^=1u<<IJ[I[q]|(y&-y)];
    for(U q1=0;q1<10;q1++)if(z>>q1&1){
     if(W[q1])z^=W[q1];else{W[q1]=z;Seq.push_back(q);break;}
    }
   }
   assert(Seq.size()==6);
   std::array<std::array<U,44>,64> P{};
   for(U mask=1;mask<64;mask++)for(U j=0;j<20;j++){
    V h=0;for(U q=0;q<6;q++)if(mask>>q&1)h^=L[Seq[q]][j];
    for(V z=h;z;z&=z-1)P[mask][__builtin_ctzll(z)]|=1u<<j;
   }
   // Grade <= 4 precisely when some 2-plane in the six-column relation space vanishes.
   std::vector<uint8_t> SeenU(1u<<20,0);
   std::vector<U> Exact;
   for(U a=1;a<64;a++)for(U b=a+1;b<64;b++)if((a^b)>b){
    std::array<U,20>E{};U ar=0;
    for(U j=0;j<88;j++){
     U z=j<44?P[a][j]:P[b][j-44];
     while(z){U h=31-__builtin_clz(z);if(E[h])z^=E[h];else{E[h]=z;ar++;break;}}
     if(ar==20)break;
    }
    if(ar==20)continue;
    std::vector<U>K={0};
    for(U j=0;j<20;j++)if(!E[j]){
     U v=1u<<j;for(U h=j+1;h<20;h++)if(E[h]&&(pc(E[h]&v)&1))v^=1u<<h;
     U k=K.size();for(U t=0;t<k;t++){
      U u=K[t]^v;K.push_back(u);
      if(!SeenU[u]){SeenU[u]=1;Exact.push_back(u);}
     }
    }
   }
   for(U u:Exact){
    Key B{};std::array<U,4>P{};U m=0;
    for(U q:Seq){
     V z=0;for(U v=u;v;v&=v-1)z^=L[q][__builtin_ctz(v)];
     for(U i=0;i<m;i++)if(z>>P[i]&1)z^=B[i];
     if(!z)continue;
     assert(m<4);P[m]=hi1(z);B[m++]=z;
    }
    H[m]++;
    Z z=0;for(U y=w;y;y&=y-1)z|=Z(u)<<(20*__builtin_ctz(y));
    D[canon(B)].push_back({w,u,z});
   }
   H[5]+=(1u<<20)-1-Exact.size();
   if(timeout()){std::cout<<"CAP atoms "<<w<<"\n";return 0;}
  }
  std::array<std::vector<Key>,5>K;
  for(auto const&[x,Y]:D)K[size(x)].push_back(x);
  std::cout<<"ATOMS "<<cs;for(Z n:H)std::cout<<" "<<(V)n;std::cout<<"\n";
  std::cout<<"KEYS "<<cs;for(auto&Y:K)std::cout<<" "<<Y.size();std::cout<<"\n"<<std::flush;
  std::array<std::unordered_set<Key,Hash>,5>Seen;
  Seen[0].insert(Key{});
  std::vector<Key> At;
  for(U d=1;d<=3;d++)for(auto x:K[d])At.push_back(x);
  for(auto x:K[4])Seen[4].insert(x);
  V generations=0;
  for(U d=0;d<4;d++)for(auto x:Seen[d])for(auto y:At){
   if(!(++generations&65535)&&timeout()){std::cout<<"CAP independently-simple closure "<<generations<<"\n";return 0;}
   auto z=join(x,y);U k=size(z);
   if(k>d)Seen[k].insert(z);
  }
  EP Pure;for(auto x:D[Key{}])Pure.add(x.z);
  std::array<Z,18> Ptr{};EP T1;for(U i=0;i<18;i++){Ptr[i]=Pure.rem(Tar[i]);T1.add(Ptr[i]);}
  std::unordered_map<Key,std::vector<Z>,Hash> C;
  for(auto const&[g,L]:D){
   EP S;for(auto o:L)S.add(Pure.rem(o.z));auto &Y=C[g];for(Z z:S.R)if(z)Y.push_back(z);
  }
  std::array<V,5> tested{},passes{},mx{};V checks=0;
  auto visit=[&](Key const&K,U d){
   tested[d]++;std::vector<V>L=lines(K);std::array<std::vector<Z>const*,67> A{};U n=0,s=0;
   for(U e=1;e<=d;e++)for(auto J:S[d][e]){
    auto it=C.find(push(J,L));if(it!=C.end()&&!it->second.empty()){A[s++]=&it->second;n+=it->second.size();}
   }
   if(n<T1.r)return;
   EP X;for(U i=0;i<s;i++)for(Z z:*A[i])X.add(z);
   U ok=0;for(Z z:Ptr)ok+=X.rem(z)==0;
   mx[d]=std::max<V>(mx[d],ok);if(ok!=18)return;
   ++passes[d];std::cout<<"PASS "<<cs<<" "<<d<<" "<<passes[d];for(V u:K)std::cout<<" "<<u;
   std::cout<<" "<<X.r<<" "<<n<<"\n"<<std::flush;
   if(passes[d]<=512)for(U e=0;e<=d;e++)for(auto J:S[d][e]){
    auto it=D.find(push(J,L));if(it==D.end())continue;
    for(auto at:it->second)std::cout<<"TERM "<<cs<<" "<<d<<" "<<passes[d]<<" "<<at.b<<" "<<at.u<<"\n";
   }
  };
  for(U d=0;d<4;d++){
   for(auto const &x:Seen[d])visit(x,d);
   std::cout<<"GRADE "<<cs<<" "<<d<<" "<<tested[d]<<" "<<passes[d]<<" "<<mx[d]<<"\n"<<std::flush;
  }
  std::cout<<"CANDIDATES "<<cs<<" "<<Seen[4].size()<<" "<<generations<<" "<<T1.r<<"\n"<<std::flush;
  for(auto x:Seen[4]){
   visit(x,4);
   if(!(tested[4]&16383)&&timeout()){std::cout<<"CAP test "<<tested[4]<<" "<<passes[4]<<"\n";return 0;}
  }
  std::cout<<"GRADE "<<cs<<" 4 "<<tested[4]<<" "<<passes[4]<<" "<<mx[4]<<"\n";
 }
}
