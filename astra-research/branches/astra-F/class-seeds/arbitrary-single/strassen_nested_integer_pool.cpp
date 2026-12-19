#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <tuple>
#include <vector>
#include <climits>
using namespace std;
struct T{array<vector<int>,3>v;int w=1;};
using S=vector<T>;
mt19937 rng(17021423);
void erase_at(S&Z,int i){Z[i]=move(Z.back());Z.pop_back();}
bool canon(T&a){
 if(!a.w)return false;
 for(auto&v:a.v){
  int g=0;for(int x:v)g=gcd(g,x);
  if(!g)return false;
  for(int x:v)if(x){if(x<0)g=-g;break;}
  if(g!=1){for(int&x:v)x/=g;a.w*=g;}
 }
 return true;
}
bool ok(const T&a,int cap){
 int mx=abs(a.w);
 for(auto&v:a.v)for(int x:v)mx=max(mx,abs(x));
 return mx<=cap;
}
void scale(vector<int>&a,int n){for(int&x:a)x*=n;}
void add(vector<int>&a,const vector<int>&b,int n){for(unsigned i=0;i<a.size();i++)a[i]+=n*b[i];}
auto metric(const S&Z){
 int nz=0,sa=0,mx=0;
 for(auto&t:Z){
  mx=max(mx,abs(t.w));sa+=abs(t.w);
  for(auto&v:t.v)for(int x:v){nz+=x!=0;sa+=abs(x);mx=max(mx,abs(x));}
 }
 return tuple<int,int,int,int>(Z.size(),nz,mx,sa);
}
bool fif(S&Z,int i,int j,int m,int cap){
 assert(i!=j && Z[i].v[m]==Z[j].v[m]);
 if(rng()&1)swap(i,j);
 int u=(m+1)%3,v=(m+2)%3;
 if(rng()&1)swap(u,v);
 T A=Z[i],B=Z[j];int sign=(rng()&1)?1:-1;
 if(rng()&1){scale(A.v[u],A.w);scale(B.v[u],B.w);}
 else{scale(A.v[v],A.w);scale(B.v[v],B.w);}
 A.w=B.w=1;
 add(A.v[u],B.v[u],sign);
 add(B.v[v],A.v[v],-sign);
 bool a=canon(A),b=canon(B);
 if((a&&!ok(A,cap))||(b&&!ok(B,cap)))return false;
 if(a)Z[i]=move(A);else Z[i].w=0;
 if(b)Z[j]=move(B);else Z[j].w=0;
 return true;
}
void reduce(S&Z){
 for(int i=0;i<int(Z.size());i++)if(!Z[i].w){erase_at(Z,i--);}
 bool did=true;
 while(did){
  did=false;
  for(int i=0;i<int(Z.size())&&!did;i++)for(int j=i+1;j<int(Z.size())&&!did;j++){
   int m=-1,e=0;for(int a=0;a<3;a++)if(Z[i].v[a]==Z[j].v[a])++e;else m=a;
   if(e<2)continue;
   if(e==3){Z[i].w+=Z[j].w;erase_at(Z,j);if(!Z[i].w)erase_at(Z,i);}
   else{
    scale(Z[i].v[m],Z[i].w);
    add(Z[i].v[m],Z[j].v[m],Z[j].w);
    Z[i].w=1;bool a=canon(Z[i]);erase_at(Z,j);if(!a)erase_at(Z,i);
   }
   did=true;
  }
 }
}
bool randomflip(S&Z,int cap){
 vector<tuple<int,int,int>> F;
 int r=Z.size();
 for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)for(int m=0;m<3;m++)if(Z[i].v[m]==Z[j].v[m])F.emplace_back(i,j,m);
 if(F.empty())return false;
 for(unsigned k=0;k<min<unsigned>(F.size()*2,14);k++){
  auto [i,j,m]=F[rng()%F.size()];
  if(fif(Z,i,j,m,cap))return true;
 }
 return false;
}
bool expandflip(S&Z,int cap){
 int r=Z.size();
 for(int s=0;s<12;s++){
  int i=rng()%r,j=rng()%r,m=rng()%3,sign=(rng()&1)?1:-1;
  if(i==j||Z[i].v[m]==Z[j].v[m])continue;
  T I=Z[i],A=I,B=I;
  A.v[m]=Z[j].v[m];A.w*=sign;add(B.v[m],A.v[m],-sign);
  if(!canon(A)||!canon(B)||!ok(B,cap))continue;
  Z[i]=move(B);Z.push_back(move(A));
  if(fif(Z,j,r,m,cap))return true;
  Z.pop_back();Z[i]=move(I);
 }
 return false;
}
vector<long long> eval(const S&Z,int n){
 vector<long long>M(n*n*n);
 for(auto&t:Z)for(int i=0;i<n;i++)if(t.v[0][i])for(int j=0;j<n;j++)if(t.v[1][j])for(int k=0;k<n;k++)if(t.v[2][k])
  M[n*n*i+n*j+k]+=1ll*t.w*t.v[0][i]*t.v[1][j]*t.v[2][k];
 return M;
}
void print(const S&Z,long long i){
 auto [n,nz,mx,n1]=metric(Z);cout<<"verified integer rank "<<n<<" nz "<<nz<<" max "<<mx<<" l1 "<<n1<<" iteration "<<i<<"\n";
 for(auto&t:Z){
  cout<<t.w;
  for(auto&v:t.v){cout<<" |";for(int x:v)cout<<" "<<x;}
  cout<<"\n";
 }
 cout.flush();
}
int main(int argc,char**argv){
 long long steps=argc>1?stoll(argv[1]):1000000;
 int cap=argc>2?stoi(argv[2]):3,maxplus=argc>3?stoi(argv[3]):2;
 int cutoff=argc>4?stoi(argv[4]):7000;
 if(argc>5)rng.seed(stoi(argv[5]));
 int n=16,r; vector<S> P;
 vector<long long> target;
 while(cin>>r){
  assert(r>0&&r<=50);S s(r);
  for(auto&t:s){for(auto&v:t.v){v.resize(n);for(int&x:v)cin>>x;}assert(canon(t));}
  if(P.empty())target=eval(s,n);else assert(eval(s,n)==target);
  reduce(s);assert(eval(s,n)==target);P.push_back(s);
 }
 assert(!P.empty());
 S best=P.front();
 for(const auto&s:P)if(metric(s)<metric(best))best=s;
 const vector<S> seeds=P;
 S Z=best;int stale=0;
 P.erase(remove_if(P.begin(),P.end(),[&](const S& s){return s.size()>best.size()+maxplus;}),P.end());
 print(best,0);
 for(long long l=1;l<=steps;l++){
  if(++stale>cutoff||Z.size()>best.size()+maxplus){
   Z=(rng()%5==0)?seeds[rng()%seeds.size()]:P[rng()%P.size()];if(Z.size()>best.size()+maxplus)Z=best;stale=0;
  }
  S W=Z;
  bool want=Z.size()<best.size()+maxplus && rng()%((Z.size()<=best.size())?23:115)==0;
  bool b=want?expandflip(W,cap):randomflip(W,cap);
  if(!b && W.size()<best.size()+maxplus)b=expandflip(W,cap);
  if(!b){Z=(rng()%5==0)?seeds[rng()%seeds.size()]:P[rng()%P.size()];if(Z.size()>best.size()+maxplus)Z=best;stale=0;continue;}
  reduce(W);
  if(W.size()>best.size()+maxplus)continue;
  // Lax size bounds on excursions, tighten only for the certified checkpoints.
  Z.swap(W);
  if(metric(Z)<metric(best)){
   bool r=Z.size()<best.size();best=Z;assert(eval(best,n)==target);print(best,l);
   if(r){P.clear();stale=0;}
   P.push_back(best);
  }else if(Z.size()==best.size() && rng()%181==0){
   if(P.size()<200)P.push_back(Z);else P[rng()%P.size()]=Z;
  }
  if(l%100000==0)assert(eval(Z,n)==target);
 }
}
