#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using U=uint64_t;
using Key=std::array<U,7>;
struct Hash { size_t operator()(const Key& k) const { U v=0x9e3779b97f4a7c15ull;for(auto u:k){v^=u+0x9e3779b97f4a7c15ull+(v<<6)+(v>>2);}return v;} };
struct Base {
 std::array<U,64>B{};unsigned r=0;
 bool add(U x){while(x){unsigned i=__builtin_ctzll(x);if(!B[i]){B[i]=x;r++;return true;}x^=B[i];}return false;}
 U red(U x) const {for(unsigned i=0;i<64;i++)if(B[i]&&(x>>i&1))x^=B[i];return x;}
 Key small() const {Key K{};unsigned j=0;for(int i=63;i>=0;i--)if(B[i]){U u=B[i];for(unsigned k=0;k<j;k++)if((u>>__builtin_ctzll(K[k]))&1)u^=K[k];K[j++]=u;}return K;}
};
struct E {U p, v;};
struct Bucket {U p;unsigned gain;std::vector<U> y;};
unsigned n, r, q, dim, timecap; U nodecap;
std::vector<E>E0;std::vector<Base>F0;std::vector<U>best;
std::unordered_set<Key,Hash>seen; std::chrono::steady_clock::time_point start;
U nodes=0, unique=0, prunes=0, pairchecks=0, leafchecks=0, maxn=0;
bool stop=false,win=false;
bool expired(){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>=timecap;}
void finish(const Base& F){
 Base L;best.clear();for(unsigned i=0;i<E0.size();i++)if(!F.red(E0[i].p)&&L.add(E0[i].v))best.push_back(i); if(L.r>=r+q){win=true;stop=true;}
}
void run(const Base& F){
 if(stop)return;
 if(++nodes %256==0&&(nodes>=nodecap||expired())){stop=true;return;}
 if(!seen.insert(F.small()).second)return;
 unique++;Base L;std::map<U,std::vector<U>>M;
 for(auto e:E0){U z=F.red(e.p);if(z)M[z].push_back(e.v);else L.add(e.v);}
 if(F.r==q){leafchecks++; if(L.r==r+q)finish(F);return;}
 if(L.r>=r+q)return;
 unsigned need=(r+q)-L.r, d=q-F.r;
 std::vector<Bucket>B;B.reserve(M.size());std::vector<unsigned>G;
 for(auto &m:M){Base bk;std::vector<U> y;for(auto v:m.second){auto x=L.red(v);if(bk.add(x))y.push_back(x);}if(y.size()){G.push_back(y.size());B.push_back({m.first,(unsigned)y.size(),std::move(y)});}}
 std::sort(G.begin(),G.end(),std::greater<unsigned>());
 unsigned cap=(1u<<d)-1,sum=0;for(unsigned i=0;i<std::min<unsigned>(cap,G.size());i++)sum+=G[i];
 if(sum<need){prunes++;return;}
 if(d==1){for(auto &b:B)if(b.gain>=need){auto V=F;V.add(b.p);finish(V);if(stop)return;}return;}
 if(d==2){
  std::map<U,unsigned> I;for(unsigned k=0;k<B.size();k++)I[B[k].p]=k;
  for(unsigned i=0;i<B.size();i++)for(unsigned j=i+1;j<B.size();j++){
   auto m=I.find(B[i].p^B[j].p);unsigned g=0;if(m!=I.end()){if(m->second<j)continue;g=B[m->second].gain;}
   if(B[i].gain+B[j].gain+g<need)continue;pairchecks++;
   Base b;for(auto v:B[i].y)b.add(v);for(auto v:B[j].y)b.add(v);if(g)for(auto v:B[m->second].y)b.add(v);
   if(b.r>=need){auto V=F;V.add(B[i].p);V.add(B[j].p);finish(V);if(stop)return;}
  }return;
 }
 // Greedy heavy-first solely for early positive search; every occupied extension is tried.
 std::sort(B.begin(),B.end(),[](auto&x,auto&y){return x.gain!=y.gain?x.gain>y.gain:x.p<y.p;});
 for(auto&b:B){auto V=F;V.add(b.p);run(V);if(stop)return;}
}
int main(int argc,char**argv){
 std::cin>>n>>dim>>r>>q>>timecap>>nodecap; unsigned c;std::cin>>c; if(q>7||dim>63)return 2;
 for(unsigned i=0;i<n;i++){E e;std::cin>>e.p>>e.v;E0.push_back(e);}
 for(unsigned j=0;j<c;j++){unsigned z;std::cin>>z;Base B;for(unsigned i=0;i<z;i++){U x;std::cin>>x;B.add(x);}F0.push_back(B);}
 start=std::chrono::steady_clock::now();unsigned at=0;
 for(;at<F0.size();at++){if(expired()){stop=true;break;}run(F0[at]);if(stop)break;}
 if(win){std::cout<<"WIN ";for(auto i:best)std::cout<<i<<' ';std::cout<<'\n';}
 std::cout<<"DONE "<<(!stop)<<' '<<at<<' '<<F0.size()<<" nodes "<<nodes<<" flats "<<unique<<" prunes "<<prunes<<" pairs "<<pairchecks<<" leaves "<<leafchecks<<" elapsed "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<'\n';
}
