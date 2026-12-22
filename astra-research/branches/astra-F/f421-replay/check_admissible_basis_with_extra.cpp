#include <algorithm>
#include <array>
#include <cassert>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
struct Bits{
 array<uint64_t,4> a={};
 void set(int x){a[x>>6]|=1ull<<(x&63);}
 bool get(int x) const{return (a[x>>6]>>(x&63))&1;}
 void clear(int x){a[x>>6]&=~(1ull<<(x&63));}
 Bits operator&(const Bits &b)const{Bits q;for(int j=0;j<4;j++)q.a[j]=a[j]&b.a[j];return q;}
 void operator&=(const Bits &b){for(int j=0;j<4;j++)a[j]&=b.a[j];}
 void operator|=(const Bits &b){for(int j=0;j<4;j++)a[j]|=b.a[j];}
 void minus(const Bits &b){for(int j=0;j<4;j++)a[j]&=~b.a[j];}
 int pop()const{int n=0;for(auto u:a)n+=__builtin_popcountll(u);return n;}
 int first()const{for(int j=0;j<4;j++)if(a[j])return 64*j+__builtin_ctzll(a[j]);return -1;}
 bool operator==(const Bits&)const=default;
};
struct Hash{size_t operator()(Bits const&b)const{size_t h=0;for(auto x:b.a)h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);return h;}};
Bits span(vector<int>const&p){
 int C[256]={0},m=1;
 for(int u:p){for(int i=0;i<m;i++)C[i+m]=C[i]^u;m*=2;}
 Bits B;for(int i=0;i<m;i++)B.set(C[i]);return B;
}
vector<int> orthog(vector<int>const&S){
 vector<int> R;
 for(int i=1;i<256;i++){
  bool ok=true;for(int j:S)if(__builtin_parity(i&j)){ok=false;break;}
  if(ok)R.push_back(i);
 }return R;
}

#include <unordered_map>
Bits third[256][256];
unordered_set<Bits,Hash> good5,tight5,tight3;
unordered_map<Bits,Bits,Hash> fourth;
vector<int> chosen;
uint64_t nodes[9]={},reject3=0,reject5=0,dead=0;
Bits extend(const Bits&S,int v){
 Bits T=S;
 for(int k=0;k<4;k++){
   uint64_t z=S.a[k];
   while(z){int i=__builtin_ctzll(z);z&=z-1;T.set(v^(64*k+i));}
 }
 return T;
}
vector<int> basis(const vector<int>& U){
 int D[8]={};vector<int>B;
 for(int v:U){int q=v;while(q){int j=__builtin_ctz(q);if(D[j])q^=D[j];else{D[j]=q;B.push_back(v);break;}}}
 return B;
}
bool dfs(const Bits& S,Bits X,Bits E){
 int d=chosen.size();nodes[d]++;
 if(d==8){for(int i:chosen)cout<<i<<" ";cout<<" extra "<<E.first()<<endl;return true;}
 if(d>=2)X.minus(S);
 while(X.pop()>=8-d){
   int v=X.first();X.clear(v);
   Bits Y=X,F=E;
   for(int u:chosen){
    Y&=third[u][v];
    Bits B=third[u][v];B|=span({u,v});F&=B;
   }
   if(Y.pop()<7-d || !F.pop())continue;
   for(int i=0;i<d;i++)for(int j=i+1;j<d;j++){
     Bits W=span({chosen[i],chosen[j],v});
     if(tight3.count(W))F.minus(W);
   }
   if(!F.pop()){reject3++;continue;}
   bool ok=true;
   for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)for(int k=j+1;k<d;k++){
      Bits W=span({chosen[i],chosen[j],chosen[k],v});
      auto z=fourth.find(W);
      if(z!=fourth.end())W|=z->second;
      F&=W;
      if(!F.pop()){ok=false;goto exit3;}
   }
   exit3:
   if(!ok){dead++;continue;}
   for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)for(int k=j+1;k<d;k++)for(int l=k+1;l<d;l++){
      Bits W=span({chosen[i],chosen[j],chosen[k],chosen[l],v});
      if(!good5.count(W)){ok=false;goto exit4;}
      if(tight5.count(W))F.minus(W);
      if(!F.pop()){ok=false;goto exit4;}
   }
   exit4:
   if(!ok){reject5++;continue;}
   chosen.push_back(v);
   if(dfs(extend(S,v),Y,F))return true;
   chosen.pop_back();
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=5){cerr<<"usage: basis_extra allowed-5 tight-5 allowed-3 tight-3 (input subspace dimensions)\n";return 2;}
 vector<int>b(5);long n3=0;Bits zero;zero.set(0);
 unordered_set<Bits,Hash> good3;
 ifstream r(argv[1]);if(!r)return 2;
 while(r>>b[0]>>b[1]>>b[2]>>b[3]>>b[4]){
  if(basis(b).size()!=5 || *min_element(b.begin(),b.end())<1 || *max_element(b.begin(),b.end())>255)return 2;
  auto U=orthog(b);Bits B;for(int i:U)B.set(i);
  Bits V=B;V.set(0);if(!good3.insert(V).second)return 2;
  for(int i:U)for(int j:U)if(i!=j)third[i][j]|=B;
  n3++;
 }
 if(!r.eof()||!n3)return 2;
 ifstream r1(argv[2]);if(!r1)return 2;
 while(r1>>b[0]>>b[1]>>b[2]>>b[3]>>b[4]){
  auto U=orthog(b);Bits B=zero;for(int i:U)B.set(i);if(!good3.count(B)||!tight3.insert(B).second)return 2;
 }
 if(!r1.eof()||tight3.empty())return 2;
 ifstream r2(argv[3]);if(!r2)return 2;b.resize(3);
 while(r2>>b[0]>>b[1]>>b[2]){
  if(basis(b).size()!=3 || *min_element(b.begin(),b.end())<1 || *max_element(b.begin(),b.end())>255)return 2;
  auto U=orthog(b);Bits B=zero;for(int i:U)B.set(i);if(!good5.insert(B).second)return 2;
  auto D=basis(U);int L[32]={};int k=1;for(int d:D){for(int i=0;i<k;i++)L[i+k]=L[i]^d;k*=2;}
  for(int g=1;g<32;g++){
   Bits Q;
   for(int h=0;h<32;h++)if(!__builtin_parity(g&h))Q.set(L[h]);
   fourth[Q]|=B;
  }
 }
 if(!r2.eof()||good5.empty())return 2;
 ifstream r3(argv[4]);if(!r3)return 2;
 while(r3>>b[0]>>b[1]>>b[2]){
  auto U=orthog(b);Bits B=zero;for(int i:U)B.set(i);if(!good5.count(B)||!tight5.insert(B).second)return 2;
 }
 if(!r3.eof()||tight5.empty())return 2;
 cerr<<"eligible dual3="<<n3<<" t3="<<tight3.size()<<" dual5="<<good5.size()<<" t5="<<tight5.size()<<" dual4 flags="<<fourth.size()<<endl;
 Bits S,X;S.set(0);for(int i=1;i<256;i++)X.set(i);
 bool yes=dfs(S,X,X);
 cerr<<(yes?"some independent admissible basis with extra":"NO independent admissible basis with extra")<<endl;
 for(int i=0;i<=8;i++)cerr<<i<<":"<<nodes[i]<<" ";cerr<<" rejected higher flags "<<reject5<<" reject3 "<<reject3<<" killed via extra4 "<<dead<<endl;
 return yes?1:0;
}
