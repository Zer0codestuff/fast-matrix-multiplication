#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>
using Word=std::uint64_t;
struct Vec {
 static constexpr unsigned words=42;
 std::array<Word,words> v{};
 void add(unsigned x,unsigned k){
   if(!x)return;
   unsigned s=k>>6,o=k&63;
   v[s]^=Word(x)<<o;
   if(o>54)v[s+1]^=Word(x)>>(64-o);
 }
};
constexpr unsigned maxd=10;
unsigned choose(unsigned n,unsigned p){
 unsigned u=1;
 for(unsigned i=1;i<=p;i++)u=u*(n+1-i)/i;
 return u;
}
struct Chart {
 std::vector<std::vector<std::pair<unsigned,unsigned>>> C;
 unsigned rows,words,den;
 Chart()=default;
 Chart(unsigned n,unsigned p,unsigned rc){
  std::array<unsigned,1<<maxd> B{};
  for(unsigned u=0,i=0;u<(1u<<n);u++)if(__builtin_popcount(u)==int(p+1))B[u]=i++*rc;
  for(unsigned u=0;u<(1u<<n);u++)if(__builtin_popcount(u)==int(p)){
   std::vector<std::pair<unsigned,unsigned>> x;
   for(unsigned t=0;t<n;t++)if(!(u>>t&1))x.emplace_back(t,B[u|(1u<<t)]);
   C.push_back(std::move(x));
  }
  rows=choose(n,p+1)*rc;words=(rows+63)/64;den=choose(n-1,p);
  if(words>=Vec::words)std::abort();
 }
};
std::array<std::array<std::array<Chart,maxd+1>,maxd>,maxd+1> cache;
bool ready[maxd+1][maxd][maxd+1]{};
using Rec=std::array<unsigned,3>;
unsigned rank(const std::vector<Rec>& T,unsigned ra,unsigned rb,unsigned rc,unsigned mode,unsigned p,unsigned target){
 auto &K=cache[ra][p][rc];
 if(!ready[ra][p][rc]){K=Chart(ra,p,rc);ready[ra][p][rc]=true;}
 unsigned E[10][10]{};
 unsigned a=(mode+1)%3,b=(mode+2)%3;
 for(auto t:T){
  for(unsigned x=t[a];x;x&=x-1){
   unsigned j=__builtin_ctz(x);
   for(unsigned y=t[mode];y;y&=y-1)E[j][__builtin_ctz(y)]^=t[b];
  }
 }
 // Reuse a zero-free pivot array across charts, while resetting the
 // pivot-presence bits. Only existing rows are ever read.
 static std::array<Vec,2520> P;
 std::array<bool,2520> has{};
 unsigned r=0,limit=(target-1)*K.den+1;
 for(unsigned j=0;j<rb;j++)for(const auto& dom:K.C){
  Vec x;
  for(auto [h,s]:dom)x.add(E[j][h],s);
  for(int e=int(K.words)-1;e>=0;){
   Word w=x.v[e];if(!w){--e;continue;}
   unsigned v=64*e+63-__builtin_clzll(w);
   if(!has[v]){
    if(++r==limit)return r;
    has[v]=true;P[v]=x;break;
   }
   for(int h=0;h<=e;h++)x.v[h]^=P[v].v[h];
  }
 }
 return r;
}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 unsigned n,target,key;
 while(std::cin>>key>>n>>target){
  std::array<unsigned,3> R{},modes{0,1,2};
  for(unsigned&x:R){std::cin>>x;if(x==0||x>maxd)return 2;}
  std::vector<Rec>T(n);
  for(Rec&t:T)for(unsigned j=0;j<3;j++){std::cin>>t[j];if(t[j]>=(1u<<R[j]))return 3;}
  std::stable_sort(modes.begin(),modes.end(),[&](unsigned a,unsigned b){return R[a]<R[b];});
  std::tuple<unsigned,unsigned,unsigned,unsigned,unsigned>best{};
  bool done=false;
  for(unsigned m:modes){
   unsigned a=(m+1)%3,b=(m+2)%3;
   std::vector<unsigned> deg;
   for(unsigned p=0;p<R[m];p++)deg.push_back(p);
   std::sort(deg.begin(),deg.end(),[&](unsigned a,unsigned b){
       auto d=[&](unsigned x){return abs(int(2*x+1)-int(R[m]));};
       return std::pair<int,unsigned>{d(a),a}<std::pair<int,unsigned>{d(b),b};
   });
   for(unsigned p:deg){
    unsigned d=choose(R[m]-1,p),r=rank(T,R[m],R[a],R[b],m,p,target);
    auto q=std::make_tuple((r+d-1)/d,m,p,r,d);
    if((r+d-1)/d>=target){best=q;done=true;break;}
    best=std::max(best,q);
   }
   if(done)break;
  }
  auto [b,m,p,r,d]=best;
  std::cout<<key<<" "<<b<<" "<<m<<" "<<p<<" "<<r<<" "<<d<<'\n'<<std::flush;
 }
}
