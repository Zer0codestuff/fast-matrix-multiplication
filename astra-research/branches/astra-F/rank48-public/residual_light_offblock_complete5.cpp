#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <set>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <climits>
using namespace std;
using u=uint32_t;
struct Lin{
 array<u,32>q{};array<int,32>t{};int rank=0;u piv=0;
 bool add(u a,int b=0){
  while(a){
   int i=31-__builtin_clz(a);
   if(q[i]){a^=q[i];b^=t[i];}else{q[i]=a;t[i]=b;piv|=1u<<i;rank++;return true;}
  }
  return false;
 }
 pair<u,int> rem(u a)const{int b=0;while(u z=a&piv){int i=31-__builtin_clz(z);a^=q[i];b^=t[i];}return {a,b};}
};
vector<u>D;
vector<u>rank1(){
 vector<u>R{0};
 for(int a=1;a<16;a++)for(int b=1;b<16;b++){
  int x=0;for(int i=0;i<4;i++)if(a>>i&1)x|=b<<(4*i);R.push_back(x);
 }
 return R;
}
struct Buck{u q;int rows;vector<u>x;};
struct Lift{int a,b,da,db;};
array<int,65536>idempotent{};
unordered_map<u,vector<Lift>>lifts;
int matmul(int a,int b){
 int x=0;
 for(int i=0;i<4;i++){
  int y=0,z=(a>>(4*i))&15;
  while(z){int k=__builtin_ctz(z);z&=z-1;y^=(b>>(4*k))&15;}
  x|=y<<(4*i);
 }
 return x;
}
int outer4(int a,int b){int x=0;for(int j=0;j<4;j++)if(a>>j&1)x|=b<<(4*j);return x;}
bool comm(int a,int b){return matmul(a,b)==matmul(b,a);}
void all_lifts(){
 for(int a=1;a<256;a++)for(int b=1;b<256;b++){
  int a0=a&15,a1=a>>4,b0=b&15,b1=b>>4;
  u off=u(outer4(a0,b1)) | (u(outer4(a1,b0))<<16);
  lifts[off].push_back({a,b,outer4(a0,b0),outer4(a1,b1)});
 }
 lifts[0].push_back({0,0,0,0});
 for(int j=0;j<65536;j++)idempotent[j]=(matmul(j,j)==j);
}
struct Engine{
 int light,id,dim;
 array<u,8> off;
 array<int,8> A0,B0;
 Lin L0;
 set<vector<u>> seen;
 unsigned long long planes7=0,planes8=0,offbases=0,diaglifts=0,dup=0;
 void report(const array<Lift,8>&X,const array<int,8>&C){
  cout<<"VERIFIED normalized rank16 completion light "<<light<<" id "<<id<<" inactive";
  for(int j=0;j<8;j++)cout<<" "<<X[j].a<<","<<X[j].b<<","<<C[j];
  cout<<"\n";cout.flush();exit(0);
 }
 bool diagonal_finish(array<Lift,8>&X,array<int,8>&C,const array<int,8>&MA,const array<int,8>&MB,int kernel){
  ++diaglifts;
  int A=0,B=0;
  if(kernel)for(int j=0;j<8;j++)if(kernel>>j&1){A^=X[j].da;B^=X[j].db;}
  array<int,8>allowed{};
  for(int j=0;j<8;j++){
   if(idempotent[MA[j]]&&idempotent[MB[j]])allowed[j]|=1;
   if(kernel&&idempotent[MA[j]^A]&&idempotent[MB[j]^B])allowed[j]|=2;
   if(!allowed[j])return false;
  }
  int limit=kernel?256:1;
  for(int t=0;t<limit;t++){
   if(__builtin_parity(unsigned(t&light)))continue;
   bool good=true;
   for(int a=0;a<8&&good;a++){
    bool x=t>>a&1;if(!(allowed[a]>>x&1)){good=false;break;}
    int m=MA[a]^(x?A:0),n=MB[a]^(x?B:0);
    for(int b=0;b<a&&good;b++){
     bool y=t>>b&1;
     if(!comm(m,MA[b]^(y?A:0))||!comm(n,MB[b]^(y?B:0)))good=false;
    }
   }
   if(good){
    if(t)for(int i=0;i<8;i++)if(kernel>>i&1)C[i]^=t;
    report(X,C);
   }
  }
  return false;
 }
 void dolift(int k,const array<u,8>&B,array<Lift,8>&X,array<int,8>&C,array<int,8>MA,array<int,8>MB,int kernel){
  if(k==8){diagonal_finish(X,C,MA,MB,kernel);return;}
  for(const auto&t:lifts[B[k]]){
   X[k]=t;auto AA=MA,BB=MB;
   int m=C[k];while(m){int i=__builtin_ctz(m);m&=m-1;AA[i]^=t.da;BB[i]^=t.db;}
   dolift(k+1,B,X,C,AA,BB,kernel);
  }
 }
 void solvebasis(const array<u,8>&B,int want){
  Lin S;int kernel=0;
  for(int j=0;j<8;j++){
   auto [u,v]=S.rem(B[j]);
   if(!u)kernel=v^(1<<j);
   else S.add(B[j],1<<j);
  }
  if(S.rank!=want)return;
  ++offbases;
  array<int,8>C{};array<Lift,8>X;
  for(int j=0;j<8;j++){
   auto [u,v]=S.rem(off[j]);assert(u==0);
   for(int i=0;i<8;i++)if(v>>i&1)C[i]|=1<<j;
  }
  dolift(0,B,X,C,A0,B0,kernel);
 }
 void bases(const vector<u>&A,const Lin&S,array<u,8>&B,int k,int from,int want){
  if(k==8){solvebasis(B,want);return;}
  for(int i=from;i<(int)A.size();i++){
   auto T=S;T.add(A[i]);
   if(T.rank+(7-k)<want)continue;
   B[k]=A[i];
   bases(A,T,B,k+1,i+(want==8),want);
  }
 }
 void plane(vector<u> S,const Lin&F){
  for(u x:off)if(F.rem(x).first)return;
  vector<u>K;for(u a:S){u q=L0.rem(a).first;if(q)K.push_back(q);}
  vector<u>S0{0};
  for(u a:K){auto Q=S0;for(u b:Q)if(find(S0.begin(),S0.end(),a^b)==S0.end())S0.push_back(a^b);}
  sort(S0.begin(),S0.end());
  if(!seen.insert(S0).second){++dup;return;}
  if(F.rank==7)++planes7;else if(F.rank==8)++planes8;else assert(false);
  vector<u>W{0};
  for(u a:F.q)if(a){auto V=W;for(u b:V)W.push_back(a^b);}
  vector<u>B;
  for(u t:W)if((t||F.rank<8)&&lifts.count(t))B.push_back(t);
  sort(B.begin(),B.end());
  array<u,8>T{};
  bases(B,Lin{},T,0,0,F.rank);
 }
 void run(const vector<u>&W){
  for(auto q:W)L0.add(q);assert(L0.rank==dim && dim==5);
  Lin U;unordered_map<u,vector<u>>all;
  for(u x:D){
   u q=L0.rem(x).first;
   if(!q)U.add(x);
   else all[q].push_back(x);
  }
  assert(U.rank==0);
  vector<Buck>B;
  for(auto &[q,rows]:all){
   Lin S;for(auto x:rows)S.add(x);B.push_back({q,S.rank,rows});
  }
  sort(B.begin(),B.end(),[](auto&a,auto&b){return a.rows>b.rows;});
  unordered_map<u,int>P;
  vector<int>E;
  for(unsigned i=0;i<B.size();i++){P[B[i].q]=i;if(B[i].rows>=2)E.push_back(i);}
  assert(B[0].rows<6);
  for(unsigned a=0;a<B.size()&&B[a].rows*3>=7;a++)
   for(unsigned b=a+1;b<B.size()&&B[a].rows+B[b].rows*2>=7;b++){
    auto it=P.find(B[a].q^B[b].q);int c=it==P.end()?-1:it->second;
    if(c>=0&&c<(int)b)continue;
    if(B[a].rows+B[b].rows+(c<0?0:B[c].rows)<7)continue;
    Lin F;
    for(int j:{(int)a,(int)b,c})if(j>=0)for(u x:B[j].x)F.add(x);
    if(F.rank==7)plane({B[a].q,B[b].q},F);
   }
  for(int s:E){
   Lin L;for(u x:B[s].x)L.add(x);
   struct BK{u q;int t,v,r;};
   vector<BK>A0;
   for(unsigned t=0;t<B.size();t++)if(t!=(unsigned)s){
    u q=B[t].q;auto it=P.find(q^B[s].q);int v=it==P.end()?-1:it->second;
    if(v>=0&&B[v].q<q)continue;
    int r=1;
    if(B[t].rows>1||v>=0){
     auto F=L;for(u x:B[t].x)F.add(x);if(v>=0)for(u y:B[v].x)F.add(y);r=F.rank-L.rank;
    }
    A0.push_back({min(q,q^B[s].q),(int)t,v,r});
   }
   sort(A0.begin(),A0.end(),[](auto a,auto b){return a.r>b.r;});
   unordered_map<u,int>G;for(unsigned i=0;i<A0.size();i++)G[A0[i].q]=i;
   int need=8-L.rank;
   for(unsigned a=0;a<A0.size()&&A0[a].r*3>=need;a++)
    for(unsigned b=a+1;b<A0.size()&&A0[a].r+A0[b].r*2>=need;b++){
     auto it=G.find(A0[a].q^A0[b].q);int c=it==G.end()?-1:it->second;
     if(c>=0&&c<(int)b)continue;
     if(A0[a].r+A0[b].r+(c<0?0:A0[c].r)<need)continue;
     Lin F=L;
     for(int q:{(int)a,(int)b,c})if(q>=0){
      for(u x:B[A0[q].t].x)F.add(x);
      if(A0[q].v>=0)for(u x:B[A0[q].v].x)F.add(x);
     }
     if(F.rank==8)plane({B[s].q,A0[a].q,A0[b].q},F);
    }
  }
  cout<<"COMPLETE projector "<<id<<" planes7 "<<planes7<<" planes8 "<<planes8<<" repeated "<<dup<<" bases "<<offbases<<" lifts "<<diaglifts<<"\n";cout.flush();
 }
};
int main(){
 all_lifts();auto R=rank1();for(auto a:R)for(auto b:R)if(a||b)D.push_back(a|(b<<16));
 Engine F;
 while(cin>>F.light>>F.id>>F.dim){
  vector<u>W(F.dim);for(auto& x:W)cin>>x;
  for(int i=0;i<8;i++)cin>>F.off[i]>>F.A0[i]>>F.B0[i];
  cout<<"checking projector "<<F.id<<" dim "<<F.dim<<"\n";cout.flush();
  F.run(W);F=Engine{};
 }
}
