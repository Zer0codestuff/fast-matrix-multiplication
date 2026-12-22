#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <algorithm>
using namespace std;
struct T {array<uint64_t,8> w{}; bool operator==(const T&o)const{return w==o.w;}};
struct Hash{size_t operator()(T const&x)const{uint64_t h=0x9e3779b97f4a7c15ULL;for(auto u:x.w)h=(h^(u+h))*0xbf58476d1ce4e5b9ULL;return h;}};
T operator^(T a,const T&b){for(int i=0;i<8;i++)a.w[i]^=b.w[i];return a;}
struct A {array<int,3> p; array<array<unsigned,256>,3> m;};
uint64_t dy[256][256];
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string F=(argc>1?argv[1]:"D975-orbits-input.txt");
 ifstream in(F);int n,g,sz,lo=argc>2?atoi(argv[2]):0,hi=argc>3?atoi(argv[3]):100000;
 in>>n>>g;T Q;for(auto& x:Q.w)in>>x;
 vector<A>B(n);for(auto& a:B){for(auto& k:a.p)in>>k;for(auto& m:a.m)for(auto&v:m)in>>v;}
 vector<tuple<int,vector<int>>> G;
 for(int i=0;i<g;i++){int h;in>>sz>>h;vector<int> v(h);for(auto&k:v)in>>k;G.push_back({sz,v});}
 for(unsigned y=1;y<256;y++)for(unsigned z=1;z<256;z++)for(int j=0;j<8;j++)if(y>>j&1)dy[y][z]|=uint64_t(z)<<(8*j);
 vector<unsigned char>vis(1<<24);T zero;
 auto term=[&](unsigned u,T&j){unsigned x=u>>16,y=u>>8&255,z=u&255;uint64_t yz=dy[y][z];
   for(;x;x&=x-1)j.w[__builtin_ctz(x)]^=yz;};
 auto show=[&](int a,const vector<unsigned>&O,const vector<unsigned>&P){
  T s;for(auto v:O)term(v,s);for(auto v:P)term(v,s);assert(s==Q);
  cout<<"FOUND "<<a<<" count "<<O.size()+P.size()<<":";
  for(const auto&A:{O,P})for(auto v:A)cout<<" "<<(v>>16)<<","<<(v>>8&255)<<","<<(v&255);
  cout<<endl;
 };
 for(int gi=lo;gi<g&&gi<hi;gi++){
  auto [sz,gens]=G[gi];if(sz<8)continue;
  vector<vector<unsigned>> S;
  array<unordered_map<T,int,Hash>,9> D;
  array<uint64_t,129> counts{};vector<A>act;for(int x:gens)act.push_back(B[x]);
  fill(vis.begin(),vis.end(),0);
  bool found=false;unsigned p[3];
  for(unsigned a=1;a<256&&!found;a++)for(unsigned b=1;b<256&&!found;b++)for(unsigned c=1;c<256;c++){
   unsigned x=a<<16|b<<8|c;if(vis[x])continue;
   array<unsigned,128>orb;orb[0]=x;vis[x]=1;unsigned end=1;
   for(unsigned k=0;k<end;k++){
    unsigned u=orb[k];p[0]=u>>16;p[1]=u>>8&255;p[2]=u&255;
    for(const A& q:act){
     unsigned w=0;for(int j=0;j<3;j++)w|=q.m[j][p[j]]<<(8*(2-q.p[j]));
     if(vis[w])continue;vis[w]=1;assert(end<orb.size());orb[end++]=w;
    }
   }
   counts[end]++;if(end>16)continue;
   T u;for(unsigned i=0;i<end;i++)term(orb[i],u);
   vector<unsigned>P(orb.begin(),orb.begin()+end);
   if(u==Q){show(gi,P,{});found=true;break;}
   if(u==zero)continue;
   T w=u^Q;
   for(unsigned j=1;j<=8&&j+end<=16;j++){
    auto it=D[j].find(w);
    if(it!=D[j].end()){show(gi,P,S[it->second]);found=true;break;}
   }
   if(found)break;
   // Check long partners processed earlier by a second scan if needed; keep only short orbits here.
   if(end<=8&&D[end].emplace(u,S.size()).second)S.push_back(move(P));
  }
  if(!found && S.size()<3500){
    vector<T>V(S.size());
    for(unsigned i=0;i<S.size();i++)for(unsigned t:S[i])term(t,V[i]);
    unordered_map<T,array<int,3>,Hash>B;
    for(int i=0;i<int(S.size());i++)B.emplace(V[i],array<int,3>{int(S[i].size()),i,-1});
    for(int i=0;i<int(S.size());i++)for(int j=i+1;j<int(S.size());j++){
      int n=S[i].size()+S[j].size();if(n>16)continue;
      T v=V[i]^V[j];
      auto p=B.find(v);
      if(p==B.end()||p->second[0]>n)B[v]={n,i,j};
    }
    cout<<" group "<<gi<<" pair sums "<<B.size()<<endl;
    for(auto const& [t,k]:B){
      auto it=B.find(t^Q);
      if(it!=B.end()&&k[0]+it->second[0]<=16){
       vector<unsigned> x,y;
       for(int id:{k[1],k[2]})if(id>=0)x.insert(x.end(),S[id].begin(),S[id].end());
       for(int id:{it->second[1],it->second[2]})if(id>=0)y.insert(y.end(),S[id].begin(),S[id].end());
       show(gi,x,y);found=true;break;
      }
    }
  }
  cout<<"group "<<gi<<" size "<<sz<<" short "<<S.size()<<" orbit_counts";
  for(unsigned i=1;i<=128;i++)if(counts[i])cout<<" "<<i<<":"<<counts[i];cout<<endl;
  if(found)break;
 }
 return 0;
}
