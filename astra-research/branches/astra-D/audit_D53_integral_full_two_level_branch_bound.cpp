#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <unordered_map>
#include <tuple>
using namespace std;
using U=uint64_t;
struct P {array<int,8> n{};int source;array<int,3> flags{};};
struct Win {long long rank;int source=-1;array<int,3> flags{};array<int,8> n{};array<int,3> q{},hi{},m{};};
using H=map<array<int,3>,unordered_map<U,P>>;

vector<int> subsets(){
 vector<int>out;for(int u=1;u<255;u++){bool ok=true;for(int i=0;i<8;i++)if(u&(1<<i))for(int j=0;j<8;j++)if((i&j)==i&&!(u&(1<<j)))ok=false;if(ok)out.push_back(u);}return out;
}
vector<P> pareto(unordered_map<U,P>&L,const vector<int>&s){
 struct Z{P p;array<int,18> a;int total;};
 vector<Z> R;for(auto&x:L){Z w;w.p=x.second;w.total=0;assert(s.size()<=w.a.size());for(int j=0;j<s.size();j++){int a=0;for(int i=0;i<8;i++)if(s[j]&(1<<i))a+=w.p.n[i];w.a[j]=a;w.total+=a;}R.push_back(w);}
 sort(R.begin(),R.end(),[](auto &a,auto &b){return a.total<b.total;});
 vector<Z> W;for(auto &u:R){bool ok=true;for(auto&v:W){bool dom=true;for(int k=0;k<s.size()&&dom;k++)if(v.a[k]>u.a[k])dom=false;if(dom){ok=false;break;}}if(ok)W.push_back(u);}
 vector<P>M;for(auto&q:W)M.push_back(q.p);return M;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);int N,L,delta;if(!(cin>>N>>L>>delta))return 1;
 int a0=N+1;auto id=[&](int a,int b,int c){return (a*a0+b)*a0+c;};
 vector<long long>A(a0*a0*a0);for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++)cin>>A[id(a,b,c)];
 for(int a=1;a<=N;a++)for(int b=1;b<=N;b++)for(int c=1;c<=N;c++){
   if(a<=b&&b<=c)continue;
   array<int,3> q{a,b,c};sort(q.begin(),q.end());A[id(a,b,c)]=A[id(q[0],q[1],q[2])];
 }
 auto get=[&](array<int,3>q){return A[id(q[0],q[1],q[2])];};
 vector<Win>W(A.size());for(size_t j=0;j<A.size();j++)W[j].rank=A[j];
 map<array<int,3>,H> G;map<array<int,3>,int> minrank;auto S=subsets();
 for(int si=0;si<L;si++){
   int src,r;array<int,3>p;cin>>p[0]>>p[1]>>p[2]>>r>>src;vector<pair<U,int>>pat[3][8];
   for(int a=0;a<3;a++)for(int h=0;h<p[a];h++){int k;cin>>k;while(k--){U v;int j;cin>>v>>j;pat[a][h].push_back({v,j});}}
   U full=(r==64)?~0ULL:((1ULL<<r)-1);auto&H=G[p];if(!minrank[p])minrank[p]=r;else assert(minrank[p]==r);long long size=0;
   for(int i=0;i<p[0];i++)for(int j=0;j<p[1];j++)for(int k=0;k<p[2];k++){
    auto&M=H[{i,j,k}];
    for(auto[x,ix]:pat[0][i])for(auto[y,iy]:pat[1][j]){
      array<U,4>T={x&y,(~x)&y,x&(~y),(~x)&(~y)&full};
      for(auto[z,iz]:pat[2][k]){
        U id0=0;array<int,8>K;
        for(int h=0;h<4;h++){
          K[h]=__builtin_popcountll(T[h]&z);K[h+4]=__builtin_popcountll(T[h]&~z);
          id0|=(U(K[h])<<(7*h))|(U(K[h+4])<<(7*(h+4)));
        }
        M.try_emplace(id0,P{K,src,{ix,iy,iz}});
      }
    }
    size+=M.size();
   }
   cerr<<"source "<<src<<" p="<<p[0]<<p[1]<<p[2]<<" distinct profiles "<<size<<"\n";
 }
 for(auto&[p,H]:G){
  map<array<int,3>,vector<P>> Z;long long before=0,after=0;for(auto&[h,V]:H){Z[h]=pareto(V,S);before+=V.size();after+=Z[h].size();}H.clear();
  cerr<<"p="<<p[0]<<p[1]<<p[2]<<" profiles "<<before<<" => "<<after<<"\n";
  map<array<int,3>,array<int,256>> lower;
  for(auto&[m,F]:Z){
    auto&B=lower[m];B.fill(1000);
    for(auto&t:F){
      array<int,256>X{};B[0]=0;
      for(int q=1;q<256;q++){X[q]=X[q&(q-1)]+t.n[__builtin_ctz(q)];B[q]=min(B[q],X[q]);}
    }
  }
  struct Width {int q,hi,m;};
  vector<Width> opt[3][150];assert(N<150);
  for(int j=0;j<3;j++)for(int x=p[j];x<=N;x++){
    if(x%p[j]==0)opt[j][x].push_back({x/p[j],x/p[j],0});
    for(int e=1;e<=delta;e++)for(int m=1;m<p[j];m++){
      int v=x-e*m;
      if(v>=p[j]&&v%p[j]==0)opt[j][x].push_back({v/p[j],v/p[j]+e,m});
    }
  }
  for(int a=p[0];a<=N;a++)for(int b=max(a,p[1]);b<=N;b++)for(int c=max(b,p[2]);c<=N;c++){
   int key=id(a,b,c);
   for(auto x:opt[0][a])for(auto y:opt[1][b])for(auto z:opt[2][c]){

      array<int,3>q={x.q,y.q,z.q},hi={x.hi,y.hi,z.hi},m={x.m,y.m,z.m};
      if(W[key].rank<=minrank[p]*get(q))continue;
      array<long long,8>R;for(int z=0;z<8;z++)R[z]=get({(z&1)?hi[0]:q[0],(z&2)?hi[1]:q[1],(z&4)?hi[2]:q[2]});
      // Tail-count dominance is valid for each monotone rank profile.
      for(int i=0;i<8;i++)for(int j=0;j<3;j++)if(!(i&(1<<j)))assert(R[i]<=R[i|(1<<j)]);
      // Layer-cake lower price: the tail-incidence minimum is valid for each scalar cost threshold.
      auto it0=Z.find(m);if(it0==Z.end()||it0->second.empty())continue;
      std::array<int,8> order{0,1,2,3,4,5,6,7};sort(order.begin(),order.end(),[&](int a,int b){return R[a]<R[b];});
      long long lb=R[order[0]]*minrank[p];int tail=255;
      const auto &ct=lower.find(m)->second;
      for(int u=1;u<8;u++){tail^=1<<order[u-1];lb+=(R[order[u]]-R[order[u-1]])*ct[tail];}
      if(lb>=W[key].rank)continue;
      for(auto&t:it0->second){auto&n=t.n;long long r=n[0]*R[0]+n[1]*R[1]+n[2]*R[2]+n[3]*R[3]+n[4]*R[4]+n[5]*R[5]+n[6]*R[6]+n[7]*R[7];
        if(r<W[key].rank)W[key]={r,t.source,t.flags,n,q,hi,m};}
   }
  }
 }
 cout<<"[\n";bool first=true;
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)for(int c=b;c<=N;c++){auto&Z=W[id(a,b,c)];if(Z.source<0)continue;
   if(!first)cout<<",\n";first=false;cout<<"["<<a<<","<<b<<","<<c<<","<<A[id(a,b,c)]<<","<<Z.rank<<","<<Z.source;
   for(int x:Z.flags)cout<<","<<x;for(int x:Z.q)cout<<","<<x;for(int x:Z.hi)cout<<","<<x;for(int x:Z.m)cout<<","<<x;for(int x:Z.n)cout<<","<<x;cout<<"]";
 }
 cout<<"\n]\n";
}
