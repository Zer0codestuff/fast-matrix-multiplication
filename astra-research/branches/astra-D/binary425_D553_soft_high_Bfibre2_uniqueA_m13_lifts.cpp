#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,20>P{},Q{};int n=0;void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++n;return;}}}pair<U,U>solve(U a)const{U r=0;for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j],r^=Q[j];return {a,r};}};
struct E8{array<U,8>P{};int n=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++n;return;}}}bool in(U a)const{while(a){int i=31-__builtin_clz(a);if(!P[i])return false;a^=P[i];}return true;}};
U pm(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(4*j);return z;}
struct W{U p,q;array<U,16>off;};
vector<W> subs(){
 vector<W>T;for(U p=1;p<16;p++)for(U q=p+1;q<16;q++)if((p^q)>q){
  E P;P.ins(p);P.ins(q);array<U,16>V{};vector<U>free;for(int j=0;j<4;j++)if(!P.P[j])free.push_back(j);assert(free.size()==2);
  for(U b=0;b<16;b++){U x=P.solve(b).first;V[b]=((x>>free[0])&1)|(((x>>free[1])&1)<<1);}
  T.push_back({p,q,V});
 }assert(T.size()==35);return T;
}
struct St{uint64_t raw=0,charts=0,W=0,trial=0,atoms=0,row=0,col=0,full=0;array<uint64_t,10>H{};};
struct Lift{
 array<U,10>A,B,F{},F0{},F1{};array<bool,4>norm;
 vector<pair<U,int>>G;array<array<pair<U,U>,16>,16>Q{};vector<array<U,2>>tags;
 array<U,32>J0{},J1{};
 const W* w;St&S;
 Lift(const vector<U>&Z,St&S):S(S){
  E P,N;assert(Z.size()==20);++S.charts;
  for(U j=0;j<10;j++){A[j]=Z[2*j];B[j]=Z[2*j+1];P.ins(pm(A[j],B[j]),1u<<j);if(j<4){int old=N.n;N.ins(A[j]);norm[j]=N.n>old;}}
  assert(P.n==10);
  vector<int>free;for(int j=0;j<16;j++)if(!P.P[j])free.push_back(j);assert(free.size()==6);
  for(U a=0;a<16;a++)for(U b=1;b<16;b++){
   auto [r,c]=P.solve(pm(a,b));if(a&&!r)tags.push_back({a,b});U z=0;for(int j=0;j<6;j++)z|=((r>>free[j])&1)<<j;Q[a][b]={z,c};
  }
  for(U j=4;j<10;){U k=j+1;while(k<10&&A[k]==A[j])++k;assert(k-j<=3);G.push_back({j,k-j});j=k;}
 }
 U f(U c)const{return J0[c&31]^J1[c>>5];}
 void finish(){
  ++S.trial;for(U x=1;x<32;x++){U k=__builtin_ctz(x),j=x&(x-1);J0[x]=J0[j]^F[k];J1[x]=J1[j]^F[k+5];}
  array<U,16>T{};for(U y:{w->p,w->q,w->p^w->q})T[y]=1;
  for(auto [a,b]:tags){
   U v=f(Q[a][b].second),r=w->off[b];
   if(v==0||v==r){if(T[b])return;assert(r);T[b]=(a<<1)|(v?1:0);}
  }
  int n=0;for(U b:T)n+=(b!=0);if(n!=13)return;++S.atoms;
  for(U phi=1;phi<32;phi+=2){E R;for(U a=1;a<16;a++)if(T[a]&&__builtin_parity(phi&T[a]))R.ins(a);if(R.n!=4)return;}++S.row;
  for(U phi=1;phi<16;phi++){E R;for(U a=1;a<16;a++)if(T[a]&&__builtin_parity(phi&a))R.ins(T[a]);if(R.n!=5)return;}++S.col;
  auto rr=[&](U x,U a){auto [r,c]=Q[x>>1][a];return (r<<2)|(f(c)^(x&1?w->off[a]:0));};
  array<E8,16>D;for(U a=1;a<16;a++)if(T[a])for(U b:{1u,2u,4u,8u,16u})D[a].ins(rr(b,a));
  E8 H;for(U a=1;a<16;a++)if(T[a])for(U c=1;c<16;c++){U r=rr(T[a],c);if(r&&D[a].in(r))H.ins(r);}
  ++S.H[H.n];if(H.n!=8)return;++S.full;cout<<"SOFT8 unique 13 Bfibre2 chart "<<S.charts<<" ATOMS";for(U a=1;a<16;a++)if(T[a])cout<<' '<<a<<','<<T[a];cout<<'\n';
 }
 void dfs(U j,const vector<vector<U>>&options){
  if(j==G.size()){finish();return;}auto [k,d]=G[j];for(U m:options[j]){for(int h=0;h<d;h++)F[k+h]=(m>>(2*h))&3;dfs(j+1,options);}
 }
 void first(U j,const vector<vector<U>>&options){
  if(j==4){dfs(0,options);return;}
  F[j]=0;first(j+1,options);if(!norm[j]){F[j]=w->off[B[j]];first(j+1,options);}
 }
 void run(const vector<W>&M){
  for(const auto&v:M){
   w=&v;bool ok=true;for(int j=0;j<4;j++)if(!w->off[B[j]])ok=false;if(!ok)continue;++S.W;vector<vector<U>>options; 
   for(auto [j,k]:G){
    vector<U>P;for(U mask=0;mask<(1u<<(2*k));mask++){
     E Q;for(U t=1;t<(1u<<k);t++){
      U b=0,x=0;for(U u=t;u;u&=u-1){U h=__builtin_ctz(u);b^=B[j+h];x^=(mask>>(2*h))&3;}
      if(w->off[b]&&(x==0||x==w->off[b]))Q.ins(t);
     }
     if(Q.n==k)P.push_back(mask);
    }
    options.push_back(move(P));
   }
   first(0,options);
  }
 }
};
int main(){
 vector<W>M=subs();St S;string line;
 while(getline(cin,line))if(line.starts_with("PASS ")){
  ++S.raw;istringstream I(line.substr(5));vector<U>Z;U t;while(I>>t)Z.push_back(t);Lift(Z,S).run(M);
  if(S.charts%128==0)cout<<"progress "<<S.charts<<" W "<<S.W<<" trial "<<S.trial<<" atoms "<<S.atoms<<" eval "<<S.col<<" soft "<<S.full<<endl;
 }
 cout<<"SUMMARY raw "<<S.raw<<" charts "<<S.charts<<" W "<<S.W<<" trial "<<S.trial<<" atoms "<<S.atoms<<" eval "<<S.col<<" soft "<<S.full;
 for(U i=0;i<9;i++)cout<<" ranks "<<i<<' '<<S.H[i];cout<<endl;
}
