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
   std::array<V,10>C{};
   for(U v=1;v<(1u<<20);v++){
    U j=__builtin_ctz(v),u=v^(v>>1);
    Key B{};std::array<U,4>P{};U m=0;
    for(U q=0;q<10;q++)C[q]^=L[q][j];
    for(V z:C){
     for(U i=0;i<m;i++)if(z>>P[i]&1)z^=B[i];
     if(!z)continue;
     if(m==4){m++;break;}
     P[m]=hi1(z);B[m++]=z;
    }
    H[m]++;if(m==5)continue;
    Z z=0;for(U y=w;y;y&=y-1)z|=Z(u)<<(20*__builtin_ctz(y));
    D[canon(B)].push_back({w,u,z});
   }
   if(timeout()){std::cout<<"CAP atoms "<<w<<"\n";return 0;}
  }
  std::array<std::vector<Key>,5>K;
  for(auto const&[x,Y]:D)K[size(x)].push_back(x);
  std::cout<<"ATOMS "<<cs;for(Z n:H)std::cout<<" "<<(V)n;std::cout<<"\n";
  std::cout<<"KEYS "<<cs;for(auto&Y:K)std::cout<<" "<<Y.size();std::cout<<"\n"<<std::flush;
  std::unordered_map<V,std::vector<Key>> P2;
  std::unordered_map<Key,std::vector<Key>,Hash> P3;
  for(auto x:K[2])for(V v:lines(x))if(v)P2[v].push_back(x);
  for(auto x:K[3]){auto L=lines(x);for(auto J:S[3][2])P3[push(J,L)].push_back(x);}
  std::array<std::unordered_set<Key,Hash>,5>Seen;
  for(U d=0;d<5;d++)for(auto x:K[d])Seen[d].insert(x);
  for(auto x:K[1])for(auto y:K[1]){auto z=join(x,y);if(size(z)==2)Seen[2].insert(z);}
  for(auto x:Seen[2])for(auto y:K[1]){auto z=join(x,y);if(size(z)==3)Seen[3].insert(z);}
  for(auto const&[v,L]:P2)for(U i=0;i<L.size();i++)for(U j=i+1;j<L.size();j++){
   auto z=join(L[i],L[j]);if(size(z)==3)Seen[3].insert(z);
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
  auto add=[&](Key const&x,Key const&y){++checks;auto z=join(x,y);if(size(z)==4)Seen[4].insert(z);};
  for(auto x:Seen[3]){
   for(auto y:K[1])add(x,y);
   auto L=lines(x);
   for(V u:L)if(u){auto I=P2.find(u);if(I!=P2.end())for(auto y:I->second)add(x,y);}
   for(auto J:S[3][2]){auto I=P3.find(push(J,L));if(I!=P3.end())for(auto y:I->second)add(x,y);}
   if(!(checks&65535)&&timeout()){std::cout<<"CAP synth "<<checks<<"\n";return 0;}
  }
  for(U i=0;i<K[2].size();i++)for(U j=i+1;j<K[2].size();j++)add(K[2][i],K[2][j]);
  std::cout<<"CANDIDATES "<<cs<<" "<<Seen[4].size()<<" "<<checks<<" "<<T1.r<<"\n"<<std::flush;
  for(auto x:Seen[4]){
   visit(x,4);
   if(!(tested[4]&16383)&&timeout()){std::cout<<"CAP test "<<tested[4]<<" "<<passes[4]<<"\n";return 0;}
  }
  std::cout<<"GRADE "<<cs<<" 4 "<<tested[4]<<" "<<passes[4]<<" "<<mx[4]<<"\n";
 }
}
