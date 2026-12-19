#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <unordered_set>
using namespace std; using U=uint64_t;
struct Z { U lambda; array<U,5> s{}; int rank; };
int gf2rank(U x) {array<U,7> V{};int r=0;while(x){U y=x&127;x>>=7;while(y){int j=63-__builtin_clzll(y);if(!V[j]){V[j]=y;r++;break;}y^=V[j];}}return r;}
int main(int argc,char**argv){
 int lim=stoi(argv[1]);size_t cap=stoull(argv[2]);int n,m;cin>>n>>m;
 vector<Z>A(n),G;unordered_set<U>seen;
 auto read=[](Z&z){cin>>z.lambda;for(auto&x:z.s)cin>>x;z.rank=gf2rank(z.lambda);};
 for(auto&z:A){read(z);if(z.rank!=1)return 2;}
 for(int j=0;j<m;j++){Z z;read(z);if(seen.insert(z.lambda).second)G.push_back(z);}
 long long tested=0;int most=0;
 for(size_t k=0;k<G.size()&&k<cap;k++){
    const Z z=G[k];int w=0;for(auto x:z.s)w+=__builtin_popcountll(x);
    cout<<z.lambda<<' '<<z.rank<<' '<<w-7*z.rank;for(auto x:z.s)cout<<' '<<x;cout<<'\n';
    most=max(most,z.rank);int up=7*min(z.rank+1,7)+lim;
    for(const Z&t:A){
      Z Y{};int v=0;
      for(int j=0;j<5;j++){Y.s[j]=z.s[j]^t.s[j];v+=__builtin_popcountll(Y.s[j]);if(v>up)break;}
      if(v>up)continue;
      U x=z.lambda^t.lambda;if(!x||seen.count(x))continue;
      tested++;int r=gf2rank(x),gap=v-7*r;
      if(gap<0)return 3;
      if(gap>lim)continue;
      seen.insert(x);Y.lambda=x;Y.rank=r;G.push_back(Y);
    }
    if(k%1000==0)cerr<<"step "<<k<<" of "<<G.size()<<" maxrank "<<most<<'\n';
 }
 cerr<<"end "<<min(G.size(),cap)<<" available "<<G.size()<<" rank-tests "<<tested<<" max-rank "<<most<<'\n';
}
