#include <algorithm>
#include <array>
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
Bits third[256][256];
unordered_set<Bits,Hash> good5;
vector<int> chosen;
uint64_t nodes[9]={},multi=0,passes=0, reject5=0;
bool limit=false;
bool check5(int v){
 int n=chosen.size();
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
  for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++){
   if(!good5.count(span({chosen[i],chosen[j],chosen[k],chosen[l],v})))return false;
  }
 return true;
}
bool dfs(const Bits& S,Bits X){
 int d=chosen.size();nodes[d]++;
 if(d==8){for(int i:chosen)cout<<i<<" ";cout<<endl;return true;}
 if(d>=2)X.minus(S);
 while(X.pop()>=8-d){
   int v=X.first();X.clear(v);
   if(d>=4 && !check5(v)){reject5++;continue;}
   Bits Y=X;
   for(int u:chosen)Y&=third[u][v];
   if(Y.pop()<7-d)continue;
   Bits T=S;for(int j=0;j<256;j++)if(S.get(j))T.set(j^v);
   chosen.push_back(v);
   if(dfs(T,Y))return true;
   chosen.pop_back();
 }
 return false;
}
int main(int argc,char**argv){
 ifstream r(argv[1]);vector<int>b(5);long n3=0;
 while(r>>b[0]>>b[1]>>b[2]>>b[3]>>b[4]){
  auto U=orthog(b);Bits B;for(int i:U)B.set(i);
  for(int i:U)for(int j:U)if(i!=j)third[i][j]|=B;
  n3++;
 }
 ifstream s(argv[2]);b.resize(3);
 while(s>>b[0]>>b[1]>>b[2]){
  auto U=orthog(b);Bits B;B.set(0);for(int i:U)B.set(i);
  good5.insert(B);
 }
 cerr<<"eligible dual3="<<n3<<" dual5="<<good5.size()<<endl;
 Bits S,X;S.set(0);for(int i=1;i<256;i++)X.set(i);
 bool yes=dfs(S,X);
 cerr<<(yes?"some independent admissible basis":"NO independent admissible basis")<<endl;
 for(int i=0;i<=8;i++)cerr<<i<<":"<<nodes[i]<<" ";cerr<<" rejected higher flags "<<reject5<<endl;
 return 0;
}

