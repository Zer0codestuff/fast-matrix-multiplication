#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
using namespace std;using U=uint32_t;
struct E{
 array<U,20>P{},Q{};int n=0;
 bool ins(U u,U v=0){while(u){int j=31-__builtin_clz(u);if(P[j])u^=P[j],v^=Q[j];else{P[j]=u;Q[j]=v;++n;return true;}}return false;}
 pair<U,U> solve(U u)const{U v=0;for(int j=19;j>=0;j--)if(u>>j&1)u^=P[j],v^=Q[j];return {u,v};}
};
U pm(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(4*j);return z;}
struct Stats{uint64_t charts=0,trial=0,yes=0;array<uint64_t,8>H{};};
struct Lift {
 array<U,10>a,b;
 array<array<pair<U,U>,16>,16>Q{};
 vector<array<U,3>>triple;
 vector<array<U,2>>projTags;
 Stats&S;
 Lift(const vector<U>&Z,Stats&S):S(S){
  E P;assert(Z.size()==20);++S.charts;
  for(int i=0;i<10;i++){a[i]=Z[2*i];b[i]=Z[2*i+1];assert(P.ins(pm(a[i],b[i]),1u<<i));}
  for(U x=0;x<16;x++)for(U y=1;y<16;y++){
   Q[x][y]=P.solve(pm(x,y));if(x&&!Q[x][y].first)projTags.push_back({x,y});
  }
  for(U u=1;u<32;u++)for(U v=u+1;v<32;v++)if(v<(u^v))triple.push_back({u,v,u^v});
  assert(triple.size()==155);
 }
 void finish(U alpha,U W){
  ++S.trial;array<U,32>T{};
  for(U y=1;y<16;y++)if(!__builtin_parity(y&W))T[1]|=1u<<y;
  for(auto [x,y]:projTags){
   const bool z=__builtin_parity(alpha&Q[x][y].second), f=__builtin_parity(y&W);
   if(!z)T[x<<1]|=1u<<y;
   if(z==f)T[(x<<1)|1]|=1u<<y;
  }
  E L;vector<array<U,4>>H;
  for(auto t:triple)for(U x=T[t[0]];x;x&=x-1)for(U y=T[t[1]];y;y&=y-1){
   U a=__builtin_ctz(x),b=__builtin_ctz(y);if(!(T[t[2]]>>(a^b)&1))continue;
   const auto [res,c]=Q[t[0]>>1][b];
   U w=__builtin_parity((alpha&c));if(t[0]&1)w^=__builtin_parity(W&b);
   U z=(res<<1)|w;
   if(L.ins(z))H.push_back({a,t[0],b,t[1]}); // convert to original U4,V5 convention
  }
  assert(L.n<=7);++S.H[L.n];if(L.n!=7)return;++S.yes;
  cout<<"CLEAN7_BFIBRE3 normal "<<W<<" alpha "<<alpha<<" BASIS";
  for(int i=0;i<10;i++)cout<<" ("<<a[i]<<','<<b[i]<<')';
  cout<<" HIGH";for(auto h:H)cout<<" ("<<h[0]<<','<<h[1]<<','<<h[2]<<','<<h[3]<<')';cout<<'\n';
 }
 void run(){
  for(U W=1;W<16;W++){
   U force=0;
   // These four particular active atoms were chosen as literal basis atoms before normalizing their A rays.
   for(int i=0;i<4;i++)if(!__builtin_parity(W&b[i]))force|=1u<<i;
   // An inactive equal-B group admits a rank-one generating lift iff, when entirely inside W,
   // its e0-offset vanishes. Otherwise the outside coset alone already spans the group.
   for(int j=4;j<10;){
    int i=j;bool out=false;for(;i<10&&a[i]==a[j];i++)out|=__builtin_parity(W&b[i]);
    if(!out)for(int z=j;z<i;z++)force|=1u<<z;
    j=i;
   }
   for(U q=0;q<1024;q++)if(!(q&force))finish(q,W);
  }
 }
};
int main(){
 string s;Stats S;
 while(getline(cin,s))if(s.starts_with("PASS ")){
  istringstream I(s.substr(5));vector<U>Z;U a;while(I>>a)Z.push_back(a);Lift(Z,S).run();
 }
 cout<<"SUMMARY charts "<<S.charts<<" exact lifts "<<S.trial<<" positives "<<S.yes;
 for(int k=0;k<8;k++)cout<<" rank "<<k<<' '<<S.H[k];cout<<endl;
}
