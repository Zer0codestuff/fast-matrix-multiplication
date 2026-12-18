#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <tuple>
#include <vector>
#include <climits>
#include <unordered_set>
using namespace std;
using u=uint64_t;
using T=array<int,3>;
using Scheme=vector<T>;
mt19937 rng(17021423);
void erase_at(Scheme&S,int i){S[i]=S.back();S.pop_back();}
bool nonzero(T a){return a[0]&&a[1]&&a[2];}
void flip(Scheme&S,int i,int j,int m){
 assert(i!=j && S[i][m]==S[j][m]);
 if(rng()&1)swap(i,j);
 int u=(m+1)%3,v=(m+2)%3;
 if(rng()&1)swap(u,v);
 S[i][u]^=S[j][u];
 S[j][v]^=S[i][v];
}
int reduce(Scheme&S){
 int r=0;
 for(int i=0;i<int(S.size());i++)if(!nonzero(S[i])){erase_at(S,i--);++r;}
 bool did=true;
 while(did){
  did=false;
  for(int i=0;i<int(S.size())&&!did;i++)for(int j=i+1;j<int(S.size())&&!did;j++){
   int m=-1,e=0;
   for(int a=0;a<3;a++)if(S[i][a]==S[j][a])++e;else m=a;
   if(e<2)continue;
   if(e==3){erase_at(S,j);erase_at(S,i);r+=2;}
   else{S[i][m]^=S[j][m];erase_at(S,j);assert(nonzero(S[i]));++r;}
   did=true;
  }
 }
 return r;
}
using WC=unsigned __int128;
int lead(WC x){u h=x>>64;return h?127-__builtin_clzll(h):63-__builtin_clzll(u(x));}
int bunch(WC x){u h=x;return h?__builtin_ctzll(h):64+__builtin_ctzll(u(x>>64));}
WC dyad(int a,int b){WC x=0;while(a){int k=__builtin_ctz(a);a&=a-1;x|=WC(b)<<(11*k);}return x;}
bool reduce_multilateral(Scheme&S){
 // The branch uses compressed 11×11×11 factors. Eliminate a term whenever the dyads
 // in the other two modes are linearly dependent, not only when a pair is identical.
 assert(S.size()<64);
 for(int m=0;m<3;m++){
  const int a=(m+1)%3,b=(m+2)%3;
  array<WC,121>B{};array<u,121>L{};
  for(int j=0;j<int(S.size());j++){
   assert(S[j][a]<2048 && S[j][b]<2048);
   WC d=dyad(S[j][a],S[j][b]);u rel=1ull<<j;
   while(d){int k=lead(d);if(!B[k]){B[k]=d;L[k]=rel;break;}d^=B[k];rel^=L[k];}
   if(!d){
    int v=S[j][m];assert(rel>>j&1);
    while(rel){int k=__builtin_ctzll(rel);rel&=rel-1;S[k][m]^=v;}
    reduce(S);return true;
   }
  }
 }
 return false;
}
bool randomflip(Scheme&S){
 vector<tuple<int,int,int>> F;
 int r=S.size();
 for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)for(int m=0;m<3;m++)if(S[i][m]==S[j][m])F.emplace_back(i,j,m);
 if(F.empty())return false;
 auto [i,j,m]=F[rng()%F.size()];
 flip(S,i,j,m);return true;
}
bool plusflip(Scheme&S){
 int r=S.size();
 for(int a=0;a<8;a++){
  int i=rng()%r,j=rng()%r,m=rng()%3;
  if(i==j||S[i][m]==S[j][m])continue;
  T z=S[i];z[m]=S[j][m];S[i][m]^=z[m];S.push_back(z);
  flip(S,j,r,m);
  return true;
 }
 return false;
}
vector<uint32_t> evaluate(const Scheme&S){
 vector<uint32_t>M(256);
 for(auto t:S){
  unsigned u=t[0],w=t[2];
  while(u){
   int a=__builtin_ctz(u);u&=u-1;
   unsigned x=w;while(x){int c=__builtin_ctz(x);x&=x-1;M[16*a+c]^=uint32_t(t[1]);}
  }
 }
 return M;
}
void print(const Scheme&S,long long i){
 cout<<"verified flip rank "<<S.size()<<" iteration "<<i<<" terms";
 for(auto t:S)cout<<" "<<t[0]<<","<<t[1]<<","<<t[2];
 cout<<"\n";cout.flush();
}
int main(int argc,char**argv){
 long long loops=argc>1?stoll(argv[1]):10000000;
 int maxplus=argc>2?stoi(argv[2]):2;
 int cutoff=argc>3?stoi(argv[3]):7000;
 if(argc>4)rng.seed(stoi(argv[4]));
 vector<Scheme>Pool;
 unsigned n;
 while(cin>>n){
  Scheme R(n);
  for(auto&t:R)cin>>t[0]>>t[1]>>t[2];
  Pool.push_back(R);
 }
 assert(!Pool.empty());
 auto target=evaluate(Pool[0]); Scheme best=Pool[0],S=best;
 for(auto & F:Pool){assert(evaluate(F)==target);reduce(F);if(F.size()<best.size())best=F;}
 print(best,0);
 auto seed=Pool;
 int stale=0;
 unordered_set<u> seen;
 bool sample=argc>5 && stoi(argv[5]);
 for(long long i=1;i<=loops;i++){
  if(++stale>cutoff || S.size()>best.size()+maxplus){
   S=(rng()&7)==0?seed[rng()%seed.size()]:Pool[rng()%Pool.size()];
   if(S.size()>best.size()+maxplus)S=best;
   stale=0;
  }
  Scheme U=S;
  bool wantplus=(U.size()<best.size()+maxplus) && (rng()%((U.size()<=best.size())?17:180)==0);
  bool ok=wantplus?plusflip(U):randomflip(U);
  if(!ok && U.size()<best.size()+maxplus)ok=plusflip(U);
  if(!ok){S=Pool[rng()%Pool.size()];stale=0;continue;}
  reduce(U);
  if((rng()&7)==0)while(reduce_multilateral(U)){}
  if(U.size()>best.size()+maxplus)continue;
  S.swap(U);
  if(S.size()<best.size()){
   assert(evaluate(S)==target);best=S;print(best,i);
   Pool.clear();Pool.push_back(best);stale=0;
  }else if(S.size()==best.size() && rng()%101==0){
   if(Pool.size()<300)Pool.push_back(S);else Pool[rng()%Pool.size()]=S;
   if(sample && S.size()<=17 && seen.size()<1000){
    auto O=S;sort(O.begin(),O.end());u key=0x9e3779b97f4a7c15ull;
    for(auto x:O){u h=(u(x[0])<<32)|(u(x[1])<<16)|u(x[2]);key^=h+0x9e3779b97f4a7c15ull+(key<<6)+(key>>2);}
    if(seen.insert(key).second)print(S,i);
   }
  }
  if(i%1000000==0)assert(evaluate(S)==target);
 }
}
