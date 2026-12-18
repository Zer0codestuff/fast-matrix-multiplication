#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <tuple>
#include <vector>
#include <unordered_map>
#include <climits>
#include <set>
using namespace std;
using u=uint32_t;
struct Lin{
 array<u,32>q{};int rank=0;u piv=0;
 bool add(u a){
  while(a){
   int i=31-__builtin_clz(a);
   if(q[i])a^=q[i];else{q[i]=a;piv|=1u<<i;rank++;return true;}
  }
  return false;
 }
 u rem(u a)const{while(u z=a&piv)a^=q[31-__builtin_clz(z)];return a;}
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
mt19937 rng(1145176);
void check(int light,int id,int dim,vector<u>&W){
 Lin L,U;for(u q:W)L.add(q);assert(L.rank==dim);
 unordered_map<u,vector<u>> all;vector<u>Z;
 for(u x:D){
  u t=L.rem(x);
  if(!t){if(U.add(x))Z.push_back(x);}
  else all[t].push_back(x);
 }
 vector<Buck>B;vector<int>E,K;
 for(auto &[q,rows]:all){
  Lin u=U;for(auto x:rows)u.add(x);
  B.push_back({q,u.rank-U.rank,rows});
 }
 sort(B.begin(),B.end(),[](auto&a,auto&b){return a.rows>b.rows;});
 unordered_map<u,int>P;
 array<int,12>stats{};
 for(unsigned i=0;i<B.size();i++){P[B[i].q]=i;stats[B[i].rows]++;if(B[i].rows>=2)E.push_back(i);}
 cout<<"light "<<light<<" id "<<id<<" dim "<<dim<<" base0 "<<U.rank<<" bucket ranks";for(int i=1;i<12;i++)if(stats[i])cout<<" "<<i<<":"<<stats[i];cout<<"\n";
 set<vector<u>> certificates;
 int cap=12000;
 auto certify=[&](Lin S,vector<u> R){
  for(u x:W)if(S.rem(x))return false;
  assert((int)R.size()<=8);
  vector<u>K;for(u a:R){u q=L.rem(a);if(q)K.push_back(q);}
  vector<u>S0{0};
  for(u a:K){auto Q=S0;for(u b:Q)if(find(S0.begin(),S0.end(),a^b)==S0.end())S0.push_back(a^b);}
  sort(S0.begin(),S0.end());
  if(certificates.insert(S0).second){
   cout<<"syndrome plane";for(u x:S0)cout<<" "<<x;cout<<"\n";
  }
  return (int)certificates.size()>cap;
 };
 if(U.rank==dim){cout<<"zero-bucket spans target; no nontrivial restriction\n";return;}
 auto extend=[&](Lin&A,vector<u>&R,int i){
  if(i>=0)for(u x:B[i].x)if(A.add(x))R.push_back(x);
 };
 for(unsigned a=0;a<B.size();a++){
  if(U.rank+B[a].rows<dim+1)break;
  Lin A=U;auto Z0=Z;extend(A,Z0,a);
  if(A.rank==dim+1 && certify(A,Z0))return;
 }
 int need=dim+2-U.rank;
 for(unsigned a=0;a<B.size()&&B[a].rows*3>=need;a++)
  for(unsigned b=a+1;b<B.size()&&B[a].rows+B[b].rows*2>=need;b++){
   auto it=P.find(B[a].q^B[b].q);
   int c=(it==P.end()?-1:it->second);
   if(c>=0 && c<(int)b)continue;
   if(B[a].rows+B[b].rows+(c<0?0:B[c].rows)<need)continue;
   Lin A=U;auto Z0=Z;
   for(int i:{(int)a,(int)b,c})extend(A,Z0,i);
   if(A.rank==dim+2 && certify(A,Z0))return;
  }
 if(dim==6){cout<<"exact complete syndrome plane count "<<certificates.size()<<"\n";cout.flush();return;}
 // For a 5D target, try the 3-dimensional syndrome subspaces with a
 // heavy line. If base0>0 the all-singleton case is possible and marked open.
 for(int i:E){
  Lin A=U;auto Z0=Z;extend(A,Z0,i);
  int need0=8-A.rank;u s=B[i].q;
  struct BK{u q;int a,b,r;};
  vector<BK>A0;
  for(unsigned j=0;j<B.size();j++)if(j!=(unsigned)i){
   u q=B[j].q;auto it=P.find(q^s);
   int k=it==P.end()?-1:it->second;
   if(k>=0 && B[k].q<q)continue;
   int r=1;
   if(B[j].rows>1||k>=0){
    auto X=A;auto Z1=Z0;extend(X,Z1,j);extend(X,Z1,k);r=X.rank-A.rank;
    if(X.rank==7 && certify(X,Z1))return;
   }
   A0.push_back({min(q,q^s),(int)j,k,r});
  }
  sort(A0.begin(),A0.end(),[](auto a,auto b){return a.r>b.r;});
  unordered_map<u,int>P0;for(unsigned i=0;i<A0.size();i++)P0[A0[i].q]=i;
  for(unsigned a=0;a<A0.size()&&A0[a].r*3>=need0;a++)
   for(unsigned b=a+1;b<A0.size()&&A0[a].r+A0[b].r*2>=need0;b++){
    auto it=P0.find(A0[a].q^A0[b].q);int c=it==P0.end()?-1:it->second;
    if(c>=0 && c<(int)b)continue;
    if(A0[a].r+A0[b].r+(c<0?0:A0[c].r)<need0)continue;
    auto X=A;auto Z1=Z0;
    for(int q:{(int)a,(int)b,c})if(q>=0){extend(X,Z1,A0[q].a);extend(X,Z1,A0[q].b);}
    if(X.rank==8 && certify(X,Z1))return;
   }
 }
 if(U.rank==0)cout<<"exact complete syndrome plane count "<<certificates.size()<<"\n";else cout<<"unknown (all-singleton planes not covered)\n";
 cout.flush();
}
int main(){
 auto R=rank1();for(auto a:R)for(auto b:R)if(a||b)D.push_back(a|(b<<16));
 int p,q,r;
 while(cin>>p>>q>>r){
  vector<u>W(r);for(auto& a:W)cin>>a;
  check(p,q,r,W);
 }
}
