#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct M{
 array<U,36>v{};
 M operator^(const M&b)const{M z;for(int i=0;i<36;i++)z.v[i]=v[i]^b.v[i];return z;}
 bool operator==(const M&b)const{return v==b.v;}
 int rank()const{
  array<U,36>B{};int r=0;
  for(U x:v)while(x){int j=63-__builtin_clzll(x);if(!B[j]){B[j]=x;++r;break;}x^=B[j];}
  return r;
 }
 explicit operator bool()const{for(U x:v)if(x)return true;return false;}
 vector<pair<U,U>> factor()const{
  array<U,36>P{},C{};vector<U>B;
  for(U x:v){U y=x,j0=0;while(y){int j=63-__builtin_clzll(y);if(!P[j]){
      P[j]=y;C[j]=j0^(1ULL<<B.size());B.push_back(x);break;
    }y^=P[j];j0^=C[j];}}
  vector<U>A(B.size());
  for(int i=0;i<36;i++){U y=v[i],z=0;while(y){int j=63-__builtin_clzll(y);y^=P[j];z^=C[j];}
   for(;z;z&=z-1)A[__builtin_ctzll(z)]|=1ULL<<i;
  }
  vector<pair<U,U>> out;for(size_t i=0;i<A.size();i++)out.push_back({A[i],B[i]});return out;
 }
};
M outer(U u,U v){M a;for(;u;u&=u-1)a.v[__builtin_ctzll(u)]=v;return a;}
struct State{vector<M>B;vector<int>r;int width=0;int spread=0;};
struct Job{int h,baseline;vector<int>relay;vector<U>V;vector<vector<int>>K;State S;vector<vector<U>>col,row;};
bool in(U x,const vector<U>&V){return find(V.begin(),V.end(),x)!=V.end();}
int mixed(const M& X,const vector<U>&A,const vector<U>&B){
 if(!X)return 0;
 for(U x:X.v)if(x&&!in(x,B))return 1;
 for(int j=0;j<36;j++){U w=0;for(int i=0;i<36;i++)w|=(X.v[i]>>j&1)<<i;if(w&&!in(w,A))return 1;}
 return 0;
}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 ifstream in(argv[1]);int J;in>>J;vector<Job>A(J);
 for(auto &P:A){
  int n,k;in>>P.h>>n>>k>>P.baseline;P.V.resize(n);P.S.B.resize(n);P.S.r.resize(n);P.K.resize(k);P.col.resize(n);P.row.resize(n);
  for(int i=0;i<n;i++){
   in>>P.V[i];for(U &x:P.S.B[i].v)in>>x;
   int u,v;in>>u>>v;P.col[i].resize(u);P.row[i].resize(v);
   for(U&x:P.col[i])in>>x;
   for(U&x:P.row[i])in>>x;
   P.S.r[i]=P.S.B[i].rank();P.S.width+=P.S.r[i];assert(!mixed(P.S.B[i],P.col[i],P.row[i]));
  }
  for(auto &w:P.K){int l;in>>l;w.resize(l);U s=0;for(int&i:w){in>>i;s^=P.V[i];}assert(!s);sort(w.begin(),w.end());if(w.back()>=P.baseline)P.relay.push_back(&w-&P.K[0]);assert(adjacent_find(w.begin(),w.end())==w.end());}
 }
 assert(in);
 int ms=atoi(argv[2]),seed=atoi(argv[3]);
 mt19937_64 g(seed);
 auto t0=chrono::steady_clock::now();
 auto elapsed=[&](){return chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-t0).count();};
 vector<vector<State>> pool(J);vector<uint64_t> visits(J),tested(J),new_neutral(J);vector<array<int,4>> maxima(J);
 vector<unordered_set<U>>Seen(J);int saved=0;
 auto rank_hash=[](const State&s)->U{
  U z=0xc6a4a7935bd1e995ULL;
  for(auto &m:s.B)for(U x:m.v){z^=x+0x9e3779b97f4a7c15ULL+(z<<6)+(z>>2);z=(z<<5)|(z>>59);}
  return z;
 };
 auto save=[&](const Job&p,const State&s,int j){
  int nn=0;for(auto &u:s.B)nn+=u.rank();assert(nn==s.width);
  std::string name=std::string(argv[4])+"-"+std::to_string(saved++)+"-r"+std::to_string(s.width)+"-mixed"+std::to_string(s.spread)+".txt";
  ofstream out(name);out<<"6 6 6 "<<s.width<<"\n";int a=(p.h+1)%3,b=(p.h+2)%3;
  for(int i=0;i<(int)p.V.size();i++)for(auto [x,y]:s.B[i].factor()){
   array<U,3>T{};T[p.h]=p.V[i];T[a]=x;T[b]=y;out<<T[0]<<" "<<T[1]<<" "<<T[2]<<"\n";
  }
  cout<<"candidate "<<j<<" "<<s.width<<" spread "<<s.spread<<" file "<<name<<"\n"<<flush;
 };
 for(int z=0;elapsed()<ms;z++){
  int j=g()%J;const auto &P=A[j];auto &Q=pool[j];
  State s=Q.empty()||g()%6==0?P.S:Q[g()%Q.size()];
  for(int t=0;t<280;t++){
   ++tested[j];
   auto pick=[&](){return !P.relay.empty()&&g()%5 ? P.relay[g()%P.relay.size()] : g()%P.K.size();};
   auto K=P.K[pick()];
   if(g()%4==0){
    auto &L=P.K[pick()];vector<int> O;
    set_symmetric_difference(K.begin(),K.end(),L.begin(),L.end(),back_inserter(O));K=std::move(O);
   }
   if(K.size()<2)continue;
   assert(is_sorted(K.begin(),K.end())&&adjacent_find(K.begin(),K.end())==K.end());
   auto r=[&](){return K[g()%K.size()];};
   int cap=155-s.width,best=100;M bestZ;
   array<int,32> bestR{};int tries=(g()%5==0)?2:7;
   for(int f=0;f<tries;f++){
    int u=r(),v=r();M Z;
    if(f<2)Z=s.B[u];
    else if(f<4)Z=s.B[u]^s.B[v];
    else{
     auto U=s.B[u].factor(),V=s.B[v].factor();
     if(U.empty()||V.empty())continue;
     auto X=U[g()%U.size()],Y=V[g()%V.size()];
     Z=outer(X.first,Y.second);
     if(f==6&&g()%2)Z=Z^outer(Y.first,X.second);
    }
    if(!Z)continue;
    int score=0;array<int,32> R{};int k=0;
    for(int i:K){int w=(s.B[i]^Z).rank();R[k++]=w;score+=w-s.r[i];}
    if(score>cap||score>best)continue;
    if(score<best||g()%3==0){best=score;bestZ=Z;bestR=R;}
   }
   if(best==100)continue;
   if(best>0&&g()%5==0)continue;
   int k=0;
   for(int i:K){
    s.spread-=mixed(s.B[i],P.col[i],P.row[i]);s.B[i]=s.B[i]^bestZ;
    s.spread+=mixed(s.B[i],P.col[i],P.row[i]);s.r[i]=bestR[k++];
   }
   s.width+=best;++visits[j];
   if(s.width<153){save(P,s,j);return 0;}
   if(s.width==153&&s.spread)++new_neutral[j];
   int &m=maxima[j][s.width-152];
   if(s.spread>m){m=s.spread;save(P,s,j);}
   if(s.spread&&(t%8==0||best<0)){
    U x=rank_hash(s);
    if(Seen[j].insert(x).second){
     if(Q.size()<120)Q.push_back(s);
     else{int k=g()%Q.size();if(g()%5==0||s.spread>Q[k].spread+3*(s.width-Q[k].width))Q[k]=s;}
    }
   }
   if((t&15)==0&&elapsed()>=ms)break;
  }
 }
 for(int j=0;j<J;j++){cout<<"finished "<<j<<" tests "<<tested[j]<<" visits "<<visits[j]<<" neutral "<<new_neutral[j]<<" max_spread ";for(int r:maxima[j])cout<<r<<" ";cout<<'\n';}
}
