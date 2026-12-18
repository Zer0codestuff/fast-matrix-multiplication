#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>
#include <unordered_map>
using namespace std;
using u=uint64_t;
struct Lin{
 array<int,8>b{};
 bool add(int x){
  while(x){int k=31-__builtin_clz(x);if(b[k])x^=b[k];else{b[k]=x;return true;}}
  return false;
 }
};
u prod(u x,u y){
 u z=0;
 for(int i=0;i<8;i++){
  int row=(x>>(8*i))&255, ans=0;
  while(row){int j=__builtin_ctz(row);row&=row-1;ans^=(y>>(8*j))&255;}
  z|=u(ans)<<(8*i);
 }
 return z;
}
u ab(int a,int b){u r=0;while(a){int i=__builtin_ctz(a);a&=a-1;r|=u(b)<<(8*i);}return r;}
struct node{int q;u p,r;};
vector<node> Z;
vector<vector<int>> E;
vector<vector<u>> A;
vector<u>ds;
long long visits=0;
int maxdepth=0,light,goal=7;
bool firstBit(vector<u>&B,int&x){
 for(unsigned i=0;i<B.size();i++)if(B[i]){x=64*i+__builtin_ctzll(B[i]);return true;}
 return false;
}
void clr(vector<u>&B,int x){B[x/64]&=~(1ull<<(x%64));}
void overlap(vector<u>&B,const vector<u>&C){for(unsigned i=0;i<B.size();i++)B[i]&=C[i];}
bool any(const vector<u>&B){for(u x:B)if(x)return true;return false;}
void report(const vector<int>&L){
 cout<<"VERIFIED normalized independent commuting directions, goal "<<goal<<" light "<<light<<"\n";
 for(int i:L){auto x=Z[i];cout<<x.q<<" "<<x.p<<" "<<x.r<<"\n";}
 cout.flush();exit(0);
}
void walk(vector<u> B,Lin K,vector<int>&L){
 ++visits;int d=L.size();maxdepth=max(maxdepth,d);
 if(d==goal){report(L);return;}
 // First bound independent functional directions represented in this branch.
 Lin KK=K;int n=d;
 for(unsigned i=0;i<B.size();i++)for(u x=B[i];x;x&=x-1){
  int j=64*i+__builtin_ctzll(x);
  if(KK.add(Z[j].q))n++;
  if(n>=goal)break;
 }
 if(n<goal)return;
 vector<int>C;vector<int>color;auto P=B;int k=0;
 while(any(P)){
  ++k;auto G=P;int v;
  while(firstBit(G,v)){
   clr(P,v);clr(G,v);
   C.push_back(v);color.push_back(k);
   for(unsigned j=0;j<G.size();j++)G[j]&=~A[v][j];
  }
 }
 for(int i=int(C.size())-1;i>=0;i--){
  if(d+color[i]<goal)return;
  int v=C[i];Lin L0=K;clr(B,v);
  if(!L0.add(Z[v].q))continue;
  auto B0=B;overlap(B0,A[v]);if(d<goal-1&&!any(B0))continue;
  L.push_back(v);walk(B0,L0,L);L.pop_back();
 }
}
int main(int argc,char**argv){
 if(argc>1)goal=stoi(argv[1]);
 vector<u>R;
 for(int a=1;a<256;a++)for(int b=1;b<256;b++)R.push_back(ab(a,b));
 int x,dist;u v;int con=0;
 while(cin>>light>>x>>dist>>v){
  if(dist>1)continue;
  int num=0;
  for(u r:R){u q=v^r;if(prod(q,q)==q){Z.push_back({x,q,r});num++;}}
  if(num)con++;
 }
 int N=Z.size(),W=(N+63)/64;A.assign(N,vector<u>(W));ds.assign(N,0);
 long long edges=0;
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(Z[i].q!=Z[j].q&&prod(Z[i].p,Z[j].p)==prod(Z[j].p,Z[i].p)){
  A[i][j/64]|=1ull<<(j%64);A[j][i/64]|=1ull<<(i%64);ds[i]++;ds[j]++;edges++;
 }
 cout<<"light "<<light<<" eligible directions "<<con<<" idempotent perturbation nodes "<<N<<" commuting edges "<<edges<<"\n";cout.flush();
 vector<u>B(W);for(int i=0;i<N;i++)if(ds[i]>=goal-1)B[i/64]|=1ull<<(i%64);
 Lin K;K.add(light);vector<int>C;walk(B,K,C);
 cout<<"EXACT no compatible clique of "<<goal<<" independent directions for light "<<light<<" visits "<<visits<<" max visited depth "<<maxdepth<<"\n";
}
