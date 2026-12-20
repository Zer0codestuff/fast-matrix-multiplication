#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using U=__uint128_t;
int popU(U u){return __builtin_popcountll((uint64_t)u)+__builtin_popcountll((uint64_t)(u>>64));}
struct Outer {int p[3], r,provenance; vector<array<array<int,2>,3>> M;};
struct Win {long long rank;int source=-1,mask[3]={};array<int,8> counts{};};
int main(int argc,char**argv){
 if(argc!=4)return 2;int qa=atoi(argv[1]),qb=atoi(argv[2]),qc=atoi(argv[3]);
 ios::sync_with_stdio(false);cin.tie(nullptr);int N,L;if(!(cin>>N>>L))return 1;
 int a0=N+1;auto id=[&](int a,int b,int c){return (a*a0+b)*a0+c;};
 vector<long long> A(a0*a0*a0);for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){long long x;cin>>x;A[id(a,b,c)]=x;}
 auto get=[&](array<int,3> q){if(!q[0]||!q[1]||!q[2])return 0LL;sort(q.begin(),q.end());return A[id(q[0],q[1],q[2])];};
 vector<Win> W(A.size());for(size_t j=0;j<A.size();j++)W[j].rank=A[j];
 for(int si=0;si<L;si++){
  Outer O;cin>>O.p[0]>>O.p[1]>>O.p[2]>>O.r>>O.provenance;O.M.resize(O.r);
  for(auto &T:O.M)for(auto &u:T)cin>>u[0]>>u[1];
  U full=O.r==128?~U(0):((U(1)<<O.r)-1);
  vector<pair<U,int>> pat[3][10];
  for(int j=0;j<3;j++){
    int p=O.p[j];assert(p<=9);
    for(int q=0;q<1<<p;q++){
      U S=0;for(int t=0;t<O.r;t++)if(!(O.M[t][j][0]&q)||!(O.M[t][j][1]&q))S|=U(1)<<t;
      auto &P=pat[j][__builtin_popcount(q)];bool keep=true;for(auto [v,k]:P)if((S|v)==v){keep=false;break;}if(!keep)continue;
      P.erase(remove_if(P.begin(),P.end(),[&](auto v){return (S|v.first)==S;}),P.end());P.push_back({S,q});
    }
  }
  long long improved=0;
  if(qa>=O.p[0]&&qb>=O.p[1]&&qc>=O.p[2]){int a=qa,b=qb,c=qc;
    int dim[3]={a,b,c},q[3],m[3];for(int j=0;j<3;j++){q[j]=dim[j]/O.p[j];m[j]=dim[j]%O.p[j];}
    int key=id(a,b,c);auto&A0=pat[0][m[0]];auto&A1=pat[1][m[1]];auto&A2=pat[2][m[2]];
    if(W[key].rank<=O.r*get({q[0],q[1],q[2]}))continue;
    array<long long,8> R;for(int z=0;z<8;z++)R[z]=get({q[0]+((z>>0)&1),q[1]+((z>>1)&1),q[2]+((z>>2)&1)});
    for(auto[x,ix]:A0)for(auto[y,iy]:A1){
       array<U,4>T={x&y,(~x)&y,x&(~y),(~x)&(~y)&full};
       for(auto[z,iz]:A2){
          array<int,8>K;long long r=0;
          for(int h=0;h<4;h++){
            K[h]=popU(T[h]&z);K[h+4]=popU(T[h]&~z);
            r+=K[h]*R[h]+K[h+4]*R[h+4];
          }
          if(r<W[key].rank){W[key]={r,si,{ix,iy,iz},K};improved++;}
       }
    }
  }
  cerr<<"outer #"<<si<<" provenance="<<O.provenance<<" rank="<<O.r<<" cumulative updates="<<improved<<"\n";
 }
 cout<<"[\n";bool first=true;
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){
   int key=id(a,b,c);auto &Z=W[key];if(Z.rank>=A[key])continue;
   if(!first)cout<<",\n";first=false;
   cout<<"["<<a<<","<<b<<","<<c<<","<<A[key]<<","<<Z.rank<<","<<Z.source<<","<<Z.mask[0]<<","<<Z.mask[1]<<","<<Z.mask[2];
   for(int x:Z.counts)cout<<","<<x;cout<<"]";
 }
 cout<<"\n]\n";
}
