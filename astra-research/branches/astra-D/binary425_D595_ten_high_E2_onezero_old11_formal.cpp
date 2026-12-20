#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,16>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}U rem(U a)const{for(int j=15;j>=0;j--)if(a>>j&1)a^=P[j];return a;}};
struct E64{array<W,64>P{};int r=0;void ins(W a){while(a){int j=63-__builtin_clzll(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}};
W pm(U a,U b){W t=0;for(U i=0;i<4;i++)if(a>>i&1)t|=W(b)<<(11*i);return t;}
using Perm=array<U,16>;
struct St{uint64_t roots=0,sets=0,reps=0,formal=0;map<int,uint64_t>H;};
void test(U u,const array<U,16>&I,const vector<array<U,3>>&H,U p,St&S){
 ++S.reps;E R;
 for(U q=p;q;q&=q-1){auto z=H[__builtin_ctz(q)];R.ins(I[z[0]]^I[z[1]]^I[z[2]]);}
 array<U,16>B{};set<U>same;
 for(U a=1;a<16;a++)if(I[a]){
  B[a]=R.rem(I[a]);if(!B[a]||!same.insert(B[a]).second)return;
 }
 for(U a=1;a<16;a++){E P;for(U j=1;j<16;j++)if(I[j]&&__builtin_parity(a&j))P.ins(B[j]);if(P.r<4)return;}
 E64 A;for(U a=1;a<16;a++)if(I[a])A.ins(pm(a,B[a]));if(A.r!=11)return;
 for(U q=p;q;q&=q-1){auto z=H[__builtin_ctz(q)];A.ins(pm(z[0],B[z[1]]));}
 if(A.r!=16)return;
 ++S.formal;++S.H[11-R.r];
 cout<<"FORM root "<<u<<" dim "<<11-R.r<<" B";for(U a=1;a<16;a++)if(B[a])cout<<' '<<a<<':'<<B[a];cout<<" high";for(U q=p;q;q&=q-1){auto z=H[__builtin_ctz(q)];cout<<' '<<z[0]<<','<<z[1];}cout<<'\n';
}
void solve(U hole,St&S){
 array<U,16>I{};U n=0;for(U a=1;a<16;a++)if(!(hole>>a&1))I[a]=1u<<n++;assert(n==11);
 vector<Perm>G;
 for(U a=1;a<16;a++)for(U b=1;b<16;b++)if(a!=b)for(U c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))for(U d=1;d<16;d++){
  E P;P.ins(a);P.ins(b);P.ins(c);P.ins(d);if(P.r!=4)continue;Perm X{};
  for(U v=1;v<16;v++)X[v]=(v&1?a:0)^(v&2?b:0)^(v&4?c:0)^(v&8?d:0);
  U z=0;for(U v=hole;v;v&=v-1)z|=1u<<X[__builtin_ctz(v)];if(z==hole)G.push_back(X);
 }
 for(U u=1;u<16;u++)if(I[u]){
  bool canon=true;for(const auto&P:G)if(P[u]<u){canon=false;break;}if(!canon)continue;++S.roots;
  vector<array<U,3>>H;map<array<U,3>,U>ind;
  for(U a=1;a<16;a++)if(I[a])for(U b=a+1;b<16;b++)if(I[b]){
   U c=a^b;if(c>b&&I[c]){array<U,3>T{a,b,c};ind[T]=H.size();H.push_back(T);}
  }
  assert(H.size()<32);
  vector<vector<U>>group;
  for(const auto&P:G)if(P[u]==u){
   vector<U>V;for(auto z:H){for(U &a:z)a=P[a];sort(z.begin(),z.end());V.push_back(1u<<ind.at(z));}group.push_back(V);
  }
  const U M=(1u<<H.size());
  for(U p=31;p<M;){
   ++S.sets;bool ok=true;for(auto&G0:group){U z=0;for(U q=p;q;q&=q-1)z|=G0[__builtin_ctz(q)];if(z<p){ok=false;break;}}
   if(ok)test(u,I,H,p,S);
   U q=p&-p,z=p+q;p=(((z^p)/q)>>2)|z;
  }
  cout<<"progress holes "<<hole<<" root "<<u<<" roots "<<S.roots<<" sets "<<S.sets<<" reps "<<S.reps<<" formal "<<S.formal<<endl;
 }
}
int main(){
 St S;solve((1u<<1)|(1u<<2)|(1u<<4)|(1u<<8),S);solve((1u<<1)|(1u<<2)|(1u<<3)|(1u<<4),S);solve((1u<<1)|(1u<<2)|(1u<<4)|(1u<<7),S);
 cout<<"SUMMARY roots "<<S.roots<<" sets "<<S.sets<<" reps "<<S.reps<<" formal "<<S.formal;
 for(auto [d,n]:S.H)cout<<" dim "<<d<<' '<<n;cout<<endl;
}
