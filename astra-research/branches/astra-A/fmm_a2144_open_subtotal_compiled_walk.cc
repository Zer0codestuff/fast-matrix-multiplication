#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
#include <tuple>
using namespace std;
using A=array<uint32_t,3>;using S=vector<A>;
struct X{
 array<uint64_t,8>v{};
 int top()const{for(int j=7;j>=0;j--)if(v[j])return 64*j+63-__builtin_clzll(v[j]);return -1;}
 X operator^(const X&b)const{X z;for(int j=0;j<8;j++)z.v[j]=v[j]^b.v[j];return z;}
};
struct Job{array<int,3>d;S initial;int target;};
X dyad(uint32_t a,uint32_t b,int k){
 X x;for(;a;a&=a-1){
  int i=k*__builtin_ctz(a),w=i&63;x.v[i>>6]|=uint64_t(b)<<w;
  if(w+k>64)x.v[(i>>6)+1]|=uint64_t(b)>>(64-w);
 }return x;
}
void remove_zero(S&s){s.erase(remove_if(s.begin(),s.end(),[](A a){return !(a[0]&&a[1]&&a[2]);}),s.end());}
S compress(const S&s,int h,const array<int,3>&d){
 assert(s.size()<32);
 int a=(h+1)%3,b=(h+2)%3,k=d[b];
 array<X,512>P{};array<uint32_t,512>C{};S T;
 for(auto u:s){
  X z=dyad(u[a],u[b],k);uint32_t t=0;
  bool keep=false;
  for(int j=z.top();j>=0;j=z.top()){
   if(P[j].top()<0){P[j]=z;C[j]=t^(1U<<T.size());T.push_back(u);keep=true;break;}
   z=z^P[j];t^=C[j];
  }
  if(!keep)for(;t;t&=t-1)T[__builtin_ctz(t)][h]^=u[h];
 }
 remove_zero(T);return T;
}
void reduce(S&s,const array<int,3>&d,int start){
 remove_zero(s);
 while(true){
  S t=s;
  for(int i=0;i<3;i++){S v=compress(s,(start+i)%3,d);if(v.size()<t.size())t=move(v);}
  if(t.size()==s.size())break;
  s=move(t);
 }
 sort(s.begin(),s.end());
}
uint64_t sig(const S&s){
 uint64_t h=0x9E3779B97F4A7C15ULL;
 for(A a:s){
  uint64_t x=uint64_t(a[0])|(uint64_t(a[1])<<20)|(uint64_t(a[2])<<40);
  x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL;
  x=(x^(x>>27))*0x94D049BB133111EBULL;
  h^=(x^(x>>31))+ (h<<6)+(h>>2);
 }
 return h;
}
void flip(S&s,int i,int j,int h,int z){
 int a=(h+1+z)%3,b=(h+2-z)%3;
 s[i][a]^=s[j][a];s[j][b]^=s[i][b];
}
vector<array<int,3>> choices(const S&s){
 vector<array<int,3>> M;
 for(int i=0;i<(int)s.size();i++)for(int j=0;j<i;j++)
  for(int h=0;h<3;h++)if(s[i][h]==s[j][h])M.push_back({i,j,h});
 return M;
}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int seconds=atoi(argv[2]),extra=atoi(argv[3]);unsigned seed=strtoul(argv[4],nullptr,10);
 ifstream in(argv[1]);int J;in>>J;vector<Job> jobs(J);
 for(auto &p:jobs){
  int n;in>>n>>p.d[0]>>p.d[1]>>p.d[2]>>p.target;p.initial.resize(n);
  for(A&a:p.initial)in>>a[0]>>a[1]>>a[2];assert(in);
  for(int h=0;h<3;h++)assert(p.d[h]*p.d[(h+1)%3]<512);
 }
 vector<vector<S>>pool(J);
 vector<uint64_t> count(J),visit(J),same(J),redo(J);
 mt19937 G(seed);
 auto t0=chrono::steady_clock::now();
 auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 for(int rep=0;elapsed()<seconds;rep++){
  int j=G()%J;const auto &p=jobs[j];int n=p.initial.size(),m=p.target+extra;auto &H=pool[j];
  S s=H.empty()||G()%4==0?p.initial:H[G()%H.size()];
  unordered_set<uint64_t>M;
  for(int q=0;q<180;q++){
   ++count[j];auto f=choices(s);
   bool grow=f.empty()||(s.size()<m&&G()%5==0);
   if(grow && s.size()>=m)break;
   S u=s;
   if(grow){
    int i=G()%s.size(),k=G()%s.size(),h=G()%3;
    if(i==k||s[i][h]==s[k][h])continue;
    A a=s[i];u[i][h]^=s[k][h];a[h]=s[k][h];u.push_back(a);
    flip(u,u.size()-1,k,h,G()%2);
   }else{
    auto z=f[G()%f.size()];flip(u,z[0],z[1],z[2],G()%2);
   }
   reduce(u,p.d,G()%3);
   int r=u.size();
   if(r>m)continue;
   if(!M.insert(sig(u)).second)continue;
   ++visit[j];if(r<p.target){
    cout<<"CANDIDATE "<<j<<" "<<r<<"\n";
    for(A a:u)cout<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";
    return 0;
   }
   if(r<=p.target+1){
    ++same[j];
    if(H.size()<256)H.push_back(u);else if(G()%3==0)H[G()%H.size()]=u;
   }
   if(r<=s.size()||grow||G()%12==0)s=move(u);
  }
  redo[j]++;
 }
 for(int j=0;j<J;j++)cout<<"CLOSED_BUDGET_NOT_RANK "<<j<<" "<<count[j]<<" "<<visit[j]<<" "<<same[j]<<" "<<redo[j]<<"\n";
}
