#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <tuple>
#include <vector>
#include <unordered_map>
#include <climits>
using namespace std;
using u=uint64_t;
struct Term{int a,b,c;};
struct Lin{
 array<u,64>q{};array<uint32_t,64>p{};int rank=0;u piv=0;
 bool add(u a,uint32_t x=0){
  while(a){
   int i=63-__builtin_clzll(a);
   if(q[i]){a^=q[i];x^=p[i];}
   else{q[i]=a;p[i]=x;piv|=1ull<<i;rank++;return true;}
  }
  return false;
 }
 pair<u,uint32_t> rem(u a)const{
  uint32_t v=0;
  while(u z=a&piv){int i=63-__builtin_clzll(z);a^=q[i];v^=p[i];}
  return {a,v};
 }
};
u ab(int a,int b){u r=0;while(a){int i=__builtin_ctz(a);a&=a-1;r|=u(b)<<(8*i);}return r;}
vector<u> W;
struct Candidate{u q;uint16_t idx;};
array<u,65536>R;
vector<int> valid;
vector<Candidate> C;
Lin special;
array<array<int,17>,17> shape{};
mt19937 rng(173921);
vector<Term> reconstruct(vector<pair<int,int>>&X){
 Lin D;
 for(unsigned i=0;i<X.size();i++)assert(D.add(ab(X[i].first,X[i].second),1u<<i));
 vector<Term> Z;for(auto [a,b]:X)Z.push_back({a,b,0});
 for(int j=0;j<8;j++){
  auto [q,s]=D.rem(W[j]);assert(q==0);
  for(unsigned i=0;i<Z.size();i++)if(s>>i&1)Z[i].c|=1<<j;
 }
 for(int j=0;j<8;j++){
  u q=0;for(auto t:Z)if(t.c>>j&1)q^=ab(t.a,t.b);
  assert(q==W[j]);
 }
 return Z;
}
struct Seed{array<int,8>A,B;int v;};
int evaluate(const Seed&P,const long long n,bool quiet=false){
 Lin D,H;
 vector<pair<int,int>> X;
 for(int i=0;i<8;i++){
  int a=P.A[i],b=P.B[i];u q=ab(a,b);
  assert(D.add(q));assert(H.add(q));X.emplace_back(a,b);
 }
 for(u v:W)H.add(v);
 if(H.rank!=14)return -1;
 C.clear();
 for(int i:valid){
  u u=H.rem(R[i]).first;
  if(u==0){if(D.add(R[i]))X.emplace_back(i>>8,i&255);}
  else C.push_back({u,uint16_t(i)});
 }
 shape[H.rank][D.rank]++;
 auto report=[&](vector<pair<int,int>>Q){
  auto R=reconstruct(Q);
  assert(R.size()<=16);
  int c0=0;for(auto t:R)c0+=__builtin_parity(unsigned(t.c&P.v));
  assert(c0==8);
  cout<<"VERIFIED binary rank "<<R.size()<<" octad "<<P.v<<" attempt "<<n<<" terms";
  for(auto t:R)cout<<" "<<t.a<<","<<t.b<<","<<t.c;
  cout<<"\n";cout.flush();exit(0);
 };
 if(D.rank>=14)report(X);
 assert(D.rank<=10);
 sort(C.begin(),C.end(),[](auto a,auto b){return a.q<b.q;});
 struct Bk{u q;int a,b,extra;};
 vector<Bk>S;vector<int>E,K;
 unordered_map<u,int> look;
 int maxrank=D.rank;
 for(unsigned i=0;i<C.size();){
  unsigned j=i+1;while(j<C.size()&&C[i].q==C[j].q)j++;
  int r=1;
  if(j>i+1){
   Lin F=D;auto Y=X;
   for(unsigned k=i;k<j;k++){
    int idx=C[k].idx;
    if(F.add(R[idx]))Y.emplace_back(idx>>8,idx&255);
    if(F.rank==15)report(Y);
   }
   r=F.rank-D.rank;
  }
  int p=S.size();S.push_back({C[i].q,(int)i,(int)j,r});
  look[C[i].q]=p;
  if(r>=2)E.push_back(p);
  if(r>=4)K.push_back(p);
  maxrank=max(maxrank,D.rank+r);i=j;
 }
 auto test=[&](int a,int b){
  if(a==b)return;
  auto it=look.find(S[a].q^S[b].q);
  int c=(it==look.end()?-1:it->second);
  if(D.rank+S[a].extra+S[b].extra+(c<0?0:S[c].extra)<16)return;
  Lin F=D;auto Y=X;
  for(int s:{a,b,c})if(s>=0)for(int k=S[s].a;k<S[s].b;k++){
   int idx=C[k].idx;
   if(F.add(R[idx]))Y.emplace_back(idx>>8,idx&255);
   if(F.rank==16)report(Y);
  }
  maxrank=max(maxrank,F.rank);
 };
 for(unsigned a=0;a<E.size();a++)for(unsigned b=a+1;b<E.size();b++)test(E[a],E[b]);
 for(int a:K)for(unsigned b=0;b<S.size();b++)if(S[b].extra<2)test(a,b);
 if(!quiet && n%250==0){cout<<"rank14 trial "<<n<<" base "<<D.rank<<" buckets "<<S.size()<<" heavy "<<E.size()<<" very heavy "<<K.size()<<" best "<<maxrank<<"\n";cout.flush();}
 return maxrank;
}
Seed perturb(Seed P,int steps){
 for(int s=0;s<steps;s++){
  int u=rng()%8,v=rng()%8;if(u==v)continue;
  P.A[u]^=P.A[v];P.B[v]^=P.B[u];
 }
 return P;
}
int main(int argc,char**argv){
 for(int a=1;a<256;a++)for(int b=1;b<256;b++){
  int i=(a<<8)|b;R[i]=ab(a,b);valid.push_back(i);
 }
 int extra=argc>1?stoi(argv[1]):2000;if(argc>2)rng.seed(stoi(argv[2]));
 W.resize(8);for(u& x:W)cin>>x;
 vector<Seed>seeds;int v,n=0;
 while(cin>>v){
  Seed P;P.v=v;for(int&a:P.A)cin>>a;
  for(int&b:P.B)cin>>b;
  u want=0,got=0;
  for(int i=0;i<8;i++){if(v>>i&1)want^=W[i];got^=ab(P.A[i],P.B[i]);}
  assert(want==got);
  seeds.push_back(P);
 }
 assert(!seeds.empty());
 array<int,20>counts{};int best=-1;
 vector<Seed>elite;
 for(Seed P:seeds){
  int t=evaluate(P,n++);
  if(t>=0)counts[t]++;
  if(t>best){best=t;elite.clear();cout<<"highest diagonal+bucket matrix rank "<<best<<" at seed "<<n<<"\n";cout.flush();}
  if(t==best)elite.push_back(P);
 }
 cout<<"initial "<<n<<" octads, score histogram";for(int i=0;i<20;i++)if(counts[i])cout<<" "<<i<<":"<<counts[i];cout<<"\n";cout.flush();
 for(int l=0;l<extra;l++){
  bool prod=(rng()%4)&&!elite.empty();
  Seed S=prod?elite[rng()%elite.size()]:seeds[rng()%seeds.size()];
  Seed V=perturb(S,prod?1+(rng()%9==0):3+rng()%12);
  int t=evaluate(V,n++);
  if(t>=0)counts[t]++;
  if(t>best){best=t;elite.clear();cout<<"highest diagonal+bucket matrix rank "<<best<<" at trial "<<n<<"\n";cout.flush();}
  if(t==best){
   if(elite.size()<500)elite.push_back(V);else elite[rng()%elite.size()]=V;
  }
 }
 for(int i=8;i<=15;i++){cout<<"H rank "<<i<<" zero-syndrome base ranks";for(int j=8;j<=15;j++)if(shape[i][j])cout<<" "<<j<<":"<<shape[i][j];cout<<"\n";}
 cout<<"no rank≤16 for tested rank14 D+W octads, total trials "<<n<<", score histogram";for(int i=0;i<20;i++)if(counts[i])cout<<" "<<i<<":"<<counts[i];cout<<"\n";
}
