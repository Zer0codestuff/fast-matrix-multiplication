#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
struct VecHash { size_t operator()(const vector<uint16_t>&v) const { size_t h=0xcbf29ce484222325ULL;for(auto x:v)h=(h^x)*1099511628211ULL;return h;} };
using Vec=vector<uint16_t>;
using Mask=vector<uint8_t>;
int p,inv[1030];
int mod(int q){int x=q%p;return x<0?x+p:x;}
struct Group {
 Vec r;
 vector<int> labels;
 bool homogeneous=false;
 int eweight=0;
};
struct Mode {
 int q,d;
 vector<int> always;
 vector<Group> G;
};
struct State {
 Mask kill;
 int score=0;
};
Mode make_mode(int n,int q,int d,istream &in){
 Mode F;F.q=q;F.d=d;
 unordered_map<Vec,int,VecHash> H;
 Vec v(q+d);
 for(int i=0;i<n;i++){
  for(auto&x:v){int z;in>>z;x=mod(z);}
  int c=0;while(c<q&&!v[c])c++;
  bool orig=true;int s=0;for(int j=0;j<q;j++)if(v[j])s++;
  for(int j=q;j<q+d;j++)if(v[j]){orig=false;break;}
  if(c==q){if(orig)F.always.push_back(i);continue;}
  int f=inv[v[c]];for(auto&x:v)x=mod(x*f);
  auto [it,new0]=H.emplace(v,F.G.size());
  if(new0)F.G.push_back(Group{v,{i},orig,s});
  else F.G[it->second].labels.push_back(i);
 }
 return F;
}
void mark(Mask&m,const vector<int>&L){for(int i:L)m[i]=1;}
State baseline(const Mode&M,int n){
 State S{Mask(n,0),0};mark(S.kill,M.always);
 for(const auto&g:M.G)if(g.homogeneous)mark(S.kill,g.labels);
 S.score=accumulate(S.kill.begin(),S.kill.end(),0);
 return S;
}
struct Echelon{
 int q,N;
 vector<Vec> P;
 Echelon(int q,int d):q(q),N(q+d),P(q){}
 bool impose(Vec v){
  for(int j=0;j<q;j++)if(int x=v[j];x){
   if(P[j].empty()){
    int f=inv[x];for(int c=j;c<N;c++)v[c]=mod(v[c]*f);
    P[j]=move(v);return true;
   }
   for(int c=j;c<N;c++)v[c]=mod(int(v[c])-x*P[j][c]);
  }
  for(int c=q;c<N;c++)if(v[c])return false;
  return true;
 }
};
State make(const Mode&M,const Mask&other,int style,mt19937_64 &rng){
 int n=other.size();
 vector<pair<long long,int>> order;
 order.reserve(M.G.size());
 int noise=style%5==1?1500:style%5==2?700:style%5==3?4000:200;
 int homo=style%11<3?1500:style%11<8?100:0;
 for(int i=0;i<(int)M.G.size();i++){
  const auto&G=M.G[i];int c=0;
  for(int j:G.labels)c+=!other[j];
  long long k=1000*c+240*int(G.labels.size())-60*G.eweight+(G.homogeneous?homo:0)+(int)(rng()%noise);
  if(style%13==0&&G.homogeneous)k+=50000;
  order.emplace_back(k,i);
 }
 sort(order.rbegin(),order.rend());
 Echelon E(M.q,M.d);
 State S{Mask(n,0),0};mark(S.kill,M.always);
 for(auto [k,j]:order)if(E.impose(M.G[j].r))mark(S.kill,M.G[j].labels);
 S.score=accumulate(S.kill.begin(),S.kill.end(),0);
 return S;
}
int united(const array<State,3>& S){
 int n=0;for(int i=0;i<(int)S[0].kill.size();i++)n+=S[0].kill[i]||S[1].kill[i]||S[2].kill[i];return n;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 p=atoi(argv[1]);int budget=atoi(argv[2]),seed=atoi(argv[3]);assert(p>2&&p<1024);
 inv[1]=1;for(int i=2;i<p;i++)inv[i]=mod(-(p/i)*inv[p%i]);
 mt19937_64 rng(seed);
 int N;cin>>N;
 for(int z=0;z<N;z++){
  int id,r,n;cin>>id>>r>>n;vector<Mode>H;
  for(int k=0;k<3;k++){
   int q;cin>>q;H.push_back(make_mode(r,q,n*n,cin));
  }
  assert(cin);array<State,3> Z0;for(int i=0;i<3;i++)Z0[i]=baseline(H[i],r);
  auto best=Z0,S=Z0;
  int initial=united(S),loss=initial,upper=0,newbest=0;
  {
   Mask U(r,0);for(auto&M:H){mark(U,M.always);for(auto&G:M.G)mark(U,G.labels);}
   upper=accumulate(U.begin(),U.end(),0);
  }
  if(upper>initial)for(int j=0;j<budget;j++){
   if(j%9==0)S=j%18?best:Z0;
   int t=(j+rng()%3)%3,k=(t+1)%3,l=(t+2)%3;Mask O(r);
   for(int i=0;i<r;i++)O[i]=S[k].kill[i]||S[l].kill[i];
   State W=make(H[t],O,j,rng);
   auto Q=S;
   Q[t]=move(W);int v=united(Q),u=united(S);
   if(v>loss){best=Q;loss=v;newbest++;}
   if(v>=u||rng()%19==0)S=move(Q);
  }
  cout<<"chart "<<id<<" "<<r-initial<<" "<<r-loss<<" "<<r-upper<<" "<<newbest;
  for(auto&M:H)cout<<" "<<M.q<<":"<<M.G.size();
  cout<<"\n";
  if(loss>initial){
   cout<<"case "<<id;
   for(auto&M:best){
    cout<<" "<<M.score;for(int i=0;i<r;i++)if(M.kill[i])cout<<" "<<i;
   }
   cout<<"\n";
  }
  cout.flush();
 }
}
