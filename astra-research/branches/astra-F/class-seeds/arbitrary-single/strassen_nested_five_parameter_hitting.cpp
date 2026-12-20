#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using W=uint64_t;
struct State {std::array<W,16> x{};bool operator==(const State&) const=default;};
struct Hash{std::size_t operator()(const State &S)const{W v=0xcbf29ce484222325ULL;for(W x:S.x){v^=x;v*=0x100000001b3ULL;}return v;}};
std::array<State,48> P;
std::vector<W>E;
std::unordered_map<State,unsigned,Hash> memo;
unsigned K;
W visits=0;
template<class F> void enumerate(const State &S,F f){
 for(unsigned i=0;i<K;i++)for(W q=S.x[i];q;q&=q-1)if(!f(64*i+__builtin_ctzll(q)))return;
}
bool empty(const State &S){for(unsigned i=0;i<K;i++)if(S.x[i])return false;return true;}
bool search(State a,unsigned n,W &ans){
 ++visits;if(empty(a)){ans=0;return true;}if(!n)return false;
 auto v=memo.find(a);if(v!=memo.end()&&v->second>=n)return false;
 W U=0, J=0;unsigned low=0;
 enumerate(a,[&](unsigned i){const W x=E[i];if(!J)J=x;if(!(x&U)){U|=x;++low;}return low<=n;});
 if(low>n){memo[a]=n;return false;}
 assert(J);
 std::array<std::pair<unsigned,unsigned>,48> opt{};unsigned m=0;
 for(;J;J&=J-1){const unsigned t=__builtin_ctzll(J);unsigned p=0;for(unsigned i=0;i<K;i++)p+=__builtin_popcountll(a.x[i]&P[t].x[i]);opt[m++]={p,t};}
 std::sort(opt.begin(),opt.begin()+m,std::greater<>());
 for(unsigned j=0;j<m;j++){
  const unsigned t=opt[j].second;State B=a;
  for(unsigned i=0;i<K;i++)B.x[i]&=~P[t].x[i];
  if(search(B,n-1,ans)){ans|=W(1)<<t;return true;}
 }
 memo[a]=n;return false;
}
int main(){
 unsigned k;std::cin>>k;
 std::vector<W> R;for(W u;std::cin>>u;){assert(u&&(u>>48)==0);R.push_back(u);}
 std::sort(R.begin(),R.end(),[](W a,W b){auto w=[](W a){return std::pair{__builtin_popcountll(a),a};};return w(a)<w(b);});
 for(W z:R)if(std::none_of(E.begin(),E.end(),[&](W a){return (z&a)==a;}))E.push_back(z);
 K=(E.size()+63)/64;assert(K<=16);
 State A;
 for(unsigned i=0;i<E.size();i++){
  const W s=W(1)<<(i%64);A.x[i/64]|=s;
  for(W z=E[i];z;z&=z-1)P[__builtin_ctzll(z)].x[i/64]|=s;
 }
 W ans=0;const bool ok=search(A,k,ans);
 if(ok){assert(__builtin_popcountll(ans)<=k);for(W e:E)assert(e&ans);}
 std::cout<<ok<<' '<<ans<<' '<<E.size()<<' '<<visits<<'\n';
}
