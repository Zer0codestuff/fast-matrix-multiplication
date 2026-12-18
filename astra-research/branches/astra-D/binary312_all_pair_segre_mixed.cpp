#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <utility>
#include <fstream>
#include <stdexcept>
using namespace std;
using u=uint64_t;
struct b{
 u q[6]{};
 bool zero() const{return !(q[0]|q[1]|q[2]|q[3]|q[4]|q[5]);}
 int msb()const{
  for(int j=5;j>=0;j--)if(q[j])return 64*j+63-__builtin_clzll(q[j]);return -1;
 }
 void set(int j){q[j/64]|=1ull<<(j%64);}
 bool bit(int j)const{return (q[j/64]>>(j%64))&1ull;}
 b& operator^=(const b& w){for(int j=0;j<6;j++)q[j]^=w.q[j];return *this;}
 b operator^(const b&w)const{b a=*this;a^=w;return a;}
 int dot(const b&w)const{return __builtin_parityll((q[0]&w.q[0])^(q[1]&w.q[1])^(q[2]&w.q[2])^(q[3]&w.q[3])^(q[4]&w.q[4])^(q[5]&w.q[5]));}
};
struct El{array<b,384>P{};int r=0;
 void add(b w){
  for(int j=w.msb();j>=0;j=w.msb()){
   if(P[j].zero()){P[j]=w;r++;break;}w^=P[j];
  }
 }
 vector<b> null(int n)const{
   vector<b>Z;
   for(int j=0;j<n;j++)if(P[j].zero()){
     b x;x.set(j);
     for(int k=j+1;k<n;k++)if(!P[k].zero()&&P[k].dot(x))x.set(k);
     Z.push_back(x);
   }
   return Z;
 }
};
vector<int> bits(u x){vector<int>R;while(x){int i=__builtin_ctzll(x);R.push_back(i);x^=1ull<<i;}return R;}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 int h=atoi(argv[1]);ofstream f(argv[2]);
 const int dim[3]={49,63,63};int a=(h+1)%3,c=(h+2)%3,A=dim[a],B=dim[c],n;
 cin>>n;if(n>384)return 2;
 vector<array<u,3>>T(n);vector<vector<b>>R(A,vector<b>(B));
 for(int k=0;k<n;k++){
  auto &z=T[k];cin>>z[0]>>z[1]>>z[2];
  for(int i:bits(z[a]))for(int j:bits(z[c]))R[i][j].set(k);
 }
 El P;vector<int>U,S;
 for(int i=0;i<A;i++)U.push_back(i);
 while(!U.empty()){
   int i=-1;El K;int bv=10000;
   for(int t:U){
    El V=P;int cnt=0;
    for(const b&v:R[t])if(!v.zero()){V.add(v);cnt++;}
    int v=(V.r-P.r)*128+cnt;
    if(v<bv){bv=v;i=t;K=V;}
   }
   S.push_back(i);U.erase(find(U.begin(),U.end(),i));P=K;
 }
 if(P.r!=n){cerr<<"dependent paired columns "<<P.r<<" vs "<<n<<endl;return 3;}
 P=El();size_t cnt=0;
 for(size_t si=0;si<S.size();si++){
  int i=S[si];
  if(P.r==n)break;
  // Row image of the subspace killed by preceding rows.
  vector<u> V;
  for(const b&z:P.null(n)){
    u w=0;
    for(int j=0;j<B;j++)w|=(u(R[i][j].dot(z))<<j);
    for(const u v:V){int pivot=63-__builtin_clzll(v);if(w>>pivot&1)w^=v;}
    if(w)V.push_back(w);
  }
  if(V.size()>28)throw runtime_error("large row basis");
  u y=0;size_t cases=0,outputs=0;int maxkernel=0;
  for(u gray=1;gray<(1ull<<V.size());gray++){
    y^=V[__builtin_ctzll(gray)];
    int j=__builtin_ctzll(y);
    El K=P;
    // Process only current and later rows; earlier row vectors lie in P.
    for(size_t ti=si;ti<S.size()&&K.r<n;ti++){
      int t=S[ti];const b&v=R[t][j];
      for(int l=0;l<B;l++)if(l!=j)K.add((y>>l&1)?R[t][l]^v:R[t][l]);
    }
    if(K.r==n)continue;
    auto Q=K.null(n);cases++;
    maxkernel=max(maxkernel,int(Q.size()));if(Q.size()>24)throw runtime_error("large surviving kernel");
    b z;
    for(u g=1;g<(1ull<<Q.size());g++){
      z^=Q[__builtin_ctzll(g)];
      if(!z.dot(R[i][j]))continue;
      u x=0;
      for(size_t ti=si;ti<S.size();ti++)if(z.dot(R[S[ti]][j]))x|=1ull<<S[ti];
      ++outputs; ++cnt;
      f<<x<<' '<<y;for(u q:z.q)f<<' '<<q;f<<'\n';
    }
  }
  for(const b&v:R[i])P.add(v);
  cout<<h<<" row "<<i<<" image "<<V.size()<<" active "<<cases<<" max kernel "<<maxkernel<<" count "<<outputs<<" cum "<<cnt<<endl;
 }
 cout<<"total "<<cnt<<endl;
}
