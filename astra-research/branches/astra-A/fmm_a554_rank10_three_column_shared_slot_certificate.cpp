#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;
using Basis=std::array<U,16>;
struct Elim{
 Basis B{},C{};
 bool put(U x,U c=0){for(unsigned k=0;k<16;k++)if(x>>k&1){
  if(B[k]){x^=B[k];c^=C[k];}else{B[k]=x;C[k]=c;return true;}
 }return false;}
 std::pair<U,U> remainder(U x)const{U c=0;for(unsigned k=0;k<16;k++)if((x>>k&1)&&B[k]){x^=B[k];c^=C[k];}return {x,c};}
};
struct Atom { U x,v,w; };
Atom identify(U x){
 U a=0,b=0;
 for(unsigned i=0;i<4;i++){U y=(x>>(4*i))&15;if(!y)continue;if(a&&a!=y)return{0,0,0};a=y;b|=1u<<i;}
 return {x,a,b};
}
U project(U x,U kernelmask){
 U y=0;unsigned m=0;
 for(unsigned i=0;i<6;i++)if(!(kernelmask>>i&1)){y|=(x>>i&1)<<m;++m;}
 assert(m==4);return y;
}
struct Record {std::array<std::array<bool,16>,64> uv{},uw{};};
Record catalogue(unsigned c){
 Record R;
 const std::array<std::array<U,3>,3> y={{{1,2,0},{1,0,4},{8,16,32}}};
 std::array<U,6>S{};
 for(unsigned a=0;a<3;a++)for(unsigned inner=0;inner<2;inner++)for(unsigned j=0;j<3;j++)
  if(j!=c)S[2*a+inner]^=project(y[a][j],9u<<c)<<(4*(2*(j-(j>c))+inner));
 Elim E;for(U s:S)assert(E.put(s));
 std::map<U,std::vector<Atom>> A;
 for(U x=1;x<65536;x++){auto d=identify(x);if(d.x)A[E.remainder(x).first].push_back(d);}
 unsigned total=0;for(auto &[g,v]:A)total+=v.size();assert(total==225);
 std::vector<U> Z;for(auto &[g,v]:A)if(g)Z.push_back(g);
 unsigned possible[2]={0,0};
 for(int q=0;q<2;q++){
  const auto V=q?Z:std::vector<U>{0};
  for(U g:V){Elim F;unsigned n=0;
   for(auto x:A[0])n+=F.put(x.x);
   if(q)for(auto x:A[g])n+=F.put(x.x);
   possible[q]+=(n==unsigned(6+q));
  }
 }
 assert(!possible[0]&&!possible[1]);
 std::set<std::array<U,3>> done;unsigned bases=0;
 for(unsigned i=0;i<Z.size();i++)for(unsigned j=i+1;j<Z.size();j++){
  U a=Z[i],b=Z[j];std::array<U,3>K={a,b,a^b};std::sort(K.begin(),K.end());if(done.count(K))continue;
  std::vector<Atom> V=A[0];Elim F;unsigned n=0;
  for(auto x:V)n+=F.put(x.x);
  for(U g:K){auto p=A.find(g);if(p==A.end())continue;for(auto x:p->second){V.push_back(x);n+=F.put(x.x);}}
  if(n<8)continue;
  assert(n==8&&V.size()<30);done.insert(K);
  for(unsigned m=255;m<(1u<<V.size());){
   Elim G;unsigned n0=0;for(unsigned k=0;k<V.size();k++)if(m>>k&1)n0+=G.put(V[k].x,1u<<k);
   if(n0==8){
    unsigned ns=0;
    for(unsigned k=0;k<V.size();k++)if(m>>k&1){
     U u=0;
     for(unsigned a0=0;a0<6;a0++){auto [r,h]=G.remainder(S[a0]);assert(!r);u|=(h>>k&1)<<a0;}
     assert(u);R.uv[u][V[k].v]=true;R.uw[u][V[k].w]=true;ns++;
    }
    assert(ns==8);++bases;
   }
   unsigned low=m&-m,r=m+low;m=(((r^m)>>2)/low)|r;
  }
 }
 unsigned uv=0,uw=0;for(unsigned u=1;u<64;u++)for(unsigned n=1;n<16;n++){uv+=R.uv[u][n];uw+=R.uw[u][n];}
 std::cout<<"cut "<<c<<" rank6="<<possible[0]<<" rank7="<<possible[1]<<" rank8spaces="<<done.size()<<" bases="<<bases<<" uv="<<uv<<" uw="<<uw<<"\n";
 assert(done.size()==65 && bases==24273 && uv==300 && uw==360);
 return R;
}
int main(){
 std::array<Record,3> C={catalogue(0),catalogue(1),catalogue(2)};
 unsigned uv=0,uw=0,triples=0,lower=0,violations=0,us=0;
 for(U u=1;u<64;u++){
  std::vector<U> B,W;
  for(U v=1;v<64;v++){
   bool b=true,w=true;for(unsigned j=0;j<3;j++){
    b&=C[j].uv[u][project(v,9u<<j)];w&=C[j].uw[u][project(v,3u<<(2*j))];
   }
   if(b)B.push_back(v);
   if(w)W.push_back(v);
  }
  uv+=B.size();uw+=W.size();
  if(!B.empty()&&!W.empty())++us;
  for(U v:B)for(U w:W){++triples;if(u&15){++lower;violations+=__builtin_popcount(v&7)&1;}}
 }
 std::cout<<"allowed uv="<<uv<<" uw="<<uw<<" U="<<us<<" triples="<<triples<<" lower="<<lower<<" forbidden parity violations="<<violations<<"\n";
 assert(uv==192&&uw==168&&us==21&&triples==2064&&lower==144&&violations==0);
}
