#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using u=uint64_t;
const int N=8;
struct Lin{
 array<int,8> b{},v{};int dim=0;
 bool add(int x,int y=0){
  while(x){int k=31-__builtin_clz(x);if(b[k]){x^=b[k];y^=v[k];}else{b[k]=x;v[k]=y;++dim;return true;}}
  return false;
 }
 int eval(int x)const{int ans=0;while(x){int k=31-__builtin_clz(x);assert(b[k]);x^=b[k];ans^=v[k];}return ans;}
 vector<int> basis()const{vector<int>t;for(int x:b)if(x)t.push_back(x);return t;}
};
vector<int>span(const vector<int>&B){vector<int>S{0};for(int b:B){int n=S.size();for(int i=0;i<n;i++)S.push_back(S[i]^b);}return S;}
u colmat(u m){u y=0;for(int i=0;i<N;i++)for(int j=0;j<N;j++)if((m>>(8*i+j))&1)y|=1ull<<(8*j+i);return y;}
vector<array<int,6>> hypers;
void rref(const vector<pair<int,int>>&F,size_t i,array<int,6>&B){
 if(i==F.size()){hypers.push_back(B);return;}
 auto [j,k]=F[i];rref(F,i+1,B);B[j]^=1<<k;rref(F,i+1,B);B[j]^=1<<k;
}
void spaces(){
 for(int s=0;s<256;s++)if(__builtin_popcount(s)==6){
  array<int,6>B{};vector<pair<int,int>>F;int p=0;
  for(int j=0;j<8;j++)if(s>>j&1){B[p]=1<<j;for(int k=j+1;k<8;k++)if(!(s>>k&1))F.emplace_back(p,k);p++;}
  rref(F,0,B);
 }
 assert(hypers.size()==10795);
}
struct Record{u r;int q,rank;};
struct Run{
 array<int,256>M{};
 vector<u> rank1,rank2;
 int light,q;
 void emit(const Lin&f,int expect,vector<u>&out){
  Lin T;u word=0;
  for(int j=0;j<N;j++){int a=f.eval(1<<j);T.add(a);if(T.dim>expect)return;word|=u(a)<<(8*j);}
  if(T.dim==expect)out.push_back(word);
 }
 void get1(){
  for(int a=1;a<256;a++)for(int b=1;b<256;b++){
   bool ok=true;u r=0;
   for(int j=0;j<N;j++){
    int v=M[1<<j]^((b>>j&1)?a:0);
    if((M[v]^(__builtin_parity(unsigned(v&b))?a:0))!=v){ok=false;break;}
    r|=u((b>>j&1)?a:0)<<(8*j);
   }
   if(ok)rank1.push_back(r);
  }
 }
 void extension(const Lin&E,const vector<int>&QX,const vector<int>&QY,const vector<int>&SX,const vector<int>&SY){
  vector<pair<int,vector<int>>> add;
  for(int z:QX)add.emplace_back(z,SY);
  for(int z:QY)add.emplace_back(z,SX);
  for(unsigned i=0;i<QX.size();i++)for(int &x:add[i].second)x^=QX[i];
  if(add.empty()){emit(E,2,rank2);return;}
  auto go=[&](auto&&self,unsigned i,Lin L,Lin R)->void{
   if(i==add.size()){emit(L,2,rank2);return;}
   for(int x:add[i].second){
    auto u=L,v=R;int z=add[i].first,r=M[z]^x;v.add(r);
    if(v.dim<=2){assert(u.add(z,r));self(self,i+1,u,v);}
   }
  };
  Lin R;for(int x:E.v)R.add(x);if(R.dim<=2)go(go,0,E,R);
 }
 void get2(){
  for(const auto&U:hypers){
   Lin X,Y,Z;
   for(int z:U){X.add(M[z]);Y.add(M[z]^z);}
   auto XX=X.basis(),YY=Y.basis();auto L=X;
   for(int z:YY)L.add(z);
   if(L.dim!=X.dim+Y.dim)continue;
   for(int x:XX)Z.add(x,M[x]^x);for(int y:YY)Z.add(y,M[y]);
   vector<int>Q;
   if(L.dim<8)for(int j=0;j<8;j++)if(L.add(1<<j))Q.push_back(1<<j);
   if(Q.empty()){emit(Z,2,rank2);continue;}
   const auto SX=span(XX),SY=span(YY);
   extension(Z,Q,{},SX,SY);extension(Z,{},Q,SX,SY);
   if(Q.size()==2){Q.push_back(Q[0]^Q[1]);for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)extension(Z,{Q[i]},{Q[j]},SX,SY);}
  }
  sort(rank2.begin(),rank2.end());assert(adjacent_find(rank2.begin(),rank2.end())==rank2.end());
 }
 void go(u m,ofstream&out,int dist){
  auto n=colmat(m);for(int x=1;x<256;x++){int j=__builtin_ctz(x);M[x]=M[x^(1<<j)]^((n>>(8*j))&255);}
  if(dist<=1)get1();if(dist<=2)get2();
  for(auto a:rank1){Record r{a,q,1};out.write(reinterpret_cast<char*>(&r),sizeof(r));}
  for(auto a:rank2){Record r{a,q,2};out.write(reinterpret_cast<char*>(&r),sizeof(r));}
  cout<<light<<" "<<q<<" rank1 "<<rank1.size()<<" rank2 "<<rank2.size()<<"\n";cout.flush();
 }
};
int main(int argc,char**argv){
 assert(argc==2);ofstream out(argv[1],ios::binary);assert(out);spaces();
 int m,q,l;u v;while(cin>>m>>q>>l>>v){if(l>2)continue;Run R;R.light=m;R.q=q;R.go(v,out,l);}
}
