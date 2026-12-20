#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
using U=uint16_t;using W=uint64_t;using Q7=std::array<U,7>;
struct R{unsigned a,b,c;};std::array<R,7> F;
unsigned rank(std::array<U,16>M){unsigned k=0;for(unsigned c=0;c<16;c++){
 unsigned j=k;while(j<16&&!(M[j]>>c&1))++j;if(j==16)continue;std::swap(M[k],M[j]);for(unsigned v=k+1;v<16;v++)if(M[v]>>c&1)M[v]^=M[k];++k;
}return k;}
U pairmat(unsigned a,unsigned b){U m=0;for(unsigned i=0;i<4;i++)for(unsigned j=0;j<4;j++)m|=((a>>i&1)&&(b>>j&1))<<(4*i+j);return m;}
unsigned direct(const Q7&Q){
 std::array<U,16>M{};
 for(unsigned a=0;a<16;a++)for(unsigned b=0;b<16;b++){
  unsigned u=0;
  for(unsigned e=0;e<7;e++)if((F[e].a>>(a/4)&1)&&(F[e].b>>(b/4)&1))u^=Q[e]>>(4*(a%4)+(b%4))&1;
  M[a]|=u<<b;
 }
 return rank(M);
}
int main(int argc,char**argv){
 if(argc!=4)return 1;std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 for(auto &t:F)std::cin>>t.a>>t.b>>t.c;
 unsigned n;std::cin>>n;assert(n==36);std::array<bool,65536> native{};
 for(unsigned g=0;g<n;g++){
  std::array<U,7>A;for(auto &u:A){unsigned a,b,c;std::cin>>a>>b>>c;u=pairmat(a,b);}
  for(unsigned q=0;q<128;q++){U n=0;for(unsigned j=0;j<7;j++)if(q>>j&1)n^=A[j];native[n]=true;}
 }
 std::ifstream src(argv[1]);std::array<std::set<U>,7> N;
 for(unsigned j=0;j<7;j++){unsigned i,n;src>>i>>n;assert(i==j);for(unsigned q=0;q<n;q++){U u;src>>u;N[i].insert(u);}}
 auto qualifies=[&](const Q7&Q){for(unsigned e=0;e<7;e++)if(N[e].count(Q[e]))return true;return false;};
 std::set<Q7> all;std::ifstream a(argv[2]);Q7 Q;
 while(a>>Q[0]>>Q[1]>>Q[2]>>Q[3]>>Q[4]>>Q[5]>>Q[6]){
  assert(all.insert(Q).second);assert(qualifies(Q));for(U u:Q)assert(native[u]);assert(direct(Q)==3);
 }
 assert(all.size()==323640);
 std::ifstream b(argv[3]);W old=0,required=0;
 while(b>>Q[0]>>Q[1]>>Q[2]>>Q[3]>>Q[4]>>Q[5]>>Q[6]){
  ++old;if(!qualifies(Q)||direct(Q)!=3)continue;++required;assert(all.count(Q));
 }
 assert(old==209197);
 std::cout<<all.size()<<" distinct physical native-compatible rank-three expansions, old overlap "<<required<<"/"<<required<<'\n';
}
