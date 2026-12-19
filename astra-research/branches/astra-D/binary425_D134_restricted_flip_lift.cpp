// Rank32 lift search through a quotient of one factor space of the exact 4x2x5 MM tensor.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <chrono>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;using B=uint64_t;using T=array<U,3>;using Alg=vector<T>;
const array<int,3>D{8,10,20};
struct V {array<B,4>a{};
 int hi()const{for(int j=3;j>=0;j--)if(a[j])return 64*j+63-__builtin_clzll(a[j]);return -1;}
 void set(int j){a[j/64]|=(B(1)<<(j%64));}
 bool test(int j)const{return (a[j/64]>>(j%64))&1;}
 void clear(int j){a[j/64]^=(B(1)<<(j%64));}
 void add(const V&b){for(int j=0;j<4;j++)a[j]^=b.a[j];}
 friend V operator^(V a,const V&b){a.add(b);return a;}
};
V dy(U a,U b,int n){
 V v;
 while(a){int i=__builtin_ctz(a);a&=a-1;U c=b;
  while(c){int j=__builtin_ctz(c);c&=c-1;v.set(i*n+j);}
 }
 return v;
}
struct E{
 array<int,201>P;
 vector<V>Q;vector<B>R;
 E(){P.fill(-1);Q.reserve(32);R.reserve(32);}
 void add(V x,B y=0){for(int k;(k=x.hi())>=0;){int p=P[k];if(p<0){P[k]=Q.size();Q.push_back(x);R.push_back(y);return;}x.add(Q[p]);y^=R[p];}}
 bool solve(V x,B&y)const{for(int k;(k=x.hi())>=0;){int p=P[k];if(p<0)return false;x.add(Q[p]);y^=R[p];}return true;}
 V rem(V x)const{V y;for(int k;(k=x.hi())>=0;){int p=P[k];if(p<0){x.clear(k);y.set(k);}else x.add(Q[p]);}return y;}
};
struct Quot {int h,i,j;U g;int pivot;V miss;
 Quot(const Alg&A,int h_,U g_):h(h_),g(g_),pivot(__builtin_ctz(g)){
    i=(h+1)%3;j=(h+2)%3;if(D[i]>D[j])swap(i,j);
    for(const T&t:A)if(t[h]&(U(1)<<pivot))miss.add(dy(t[i],t[j],D[j]));
 }
 Alg shrink(const Alg&A){Alg Z;for(T t:A){if((t[h]>>pivot)&1)t[h]^=g;if(t[h])Z.push_back(t);}return Z;}
};
void tidy(Alg&A){
 for(int i=0;i<int(A.size());i++)if(!A[i][0]||!A[i][1]||!A[i][2]){A[i]=A.back();A.pop_back();i--;}
 for(int i=0;i<int(A.size());i++){
  bool again=false;
  for(int j=i+1;j<int(A.size());j++){
    int d=-1,n=0;for(int h=0;h<3;h++)if(A[i][h]!=A[j][h]){d=h;n++;}
    if(n==0){A[j]=A.back();A.pop_back();A[i]=A.back();A.pop_back();again=true;break;}
    if(n==1){A[i][d]^=A[j][d];A[j]=A.back();A.pop_back();again=true;break;}
  }
  if(again)--i;
 }
}
bool lift(Alg&A,const Quot&u,Alg&O,bool expensive){
 E e;int n=A.size();
 for(int k=0;k<n;k++)e.add(dy(A[k][u.i],A[k][u.j],D[u.j]),B(1)<<k);
 B scal=0;
 if(e.solve(u.miss,scal)){
   O=A;for(int k=0;k<n;k++)if((scal>>k)&1)O[k][u.h]^=u.g;
   return true;
 }
 if(n>=32)return false;
 // First use any remaining rank of a canonical matrix remainder.
 V M=e.rem(u.miss);E X;vector<U>B0;
 for(int k=0;k<D[u.i];k++){V x;for(int l=0;l<D[u.j];l++)if(M.test(k*D[u.j]+l))x.set(l);X.add(x);}
 if(int(X.Q.size())<=32-n){
   for(V x:X.Q)B0.push_back(U(x.a[0]));
   vector<U> A0(B0.size());E X2;for(int k=0;k<int(B0.size());k++){V y;y.a[0]=B0[k];X2.add(y,B(1)<<k);}
   for(int k=0;k<D[u.i];k++){V x;for(int l=0;l<D[u.j];l++)if(M.test(k*D[u.j]+l))x.set(l);B r=0;assert(X2.solve(x,r));for(int j=0;j<int(B0.size());j++)if((r>>j)&1)A0[j]|=U(1)<<k;}
   O=A;for(int k=0;k<int(B0.size());k++){T t{};t[u.h]=u.g;t[u.i]=A0[k];t[u.j]=B0[k];O.push_back(t);}
   B s=0;assert(e.solve(u.miss^M,s));for(int k=0;k<n;k++)if((s>>k)&1)O[k][u.h]^=u.g;
   return true;
 }
 if(!expensive)return false;
 // Exhaust all rank-one representatives in the quotient coset; B reconstructed linearly for each A.
 array<array<V,20>,10> W{};
 for(int i=0;i<D[u.i];i++)for(int j=0;j<D[u.j];j++){
  V x;x.set(i*D[u.j]+j);W[i][j]=e.rem(x);
 }
 array<V,20> R{};U a=0;
 for(int g=1;g<(1<<D[u.i]);g++){
  int k=__builtin_ctz(unsigned(g));a^=U(1)<<k;
  E QS;for(int j=0;j<D[u.j];j++){R[j].add(W[k][j]);QS.add(R[j],B(1)<<j);}
  B b=0;if(!QS.solve(M,b))continue;
  B s=0;assert(e.solve(u.miss^dy(a,U(b),D[u.j]),s));
  O=A;for(int k=0;k<n;k++)if((s>>k)&1)O[k][u.h]^=u.g;
  T t{};t[u.h]=u.g;t[u.i]=a;t[u.j]=U(b);O.push_back(t);return true;
 }
 return false;
}
int moves(Alg&A,vector<array<int,3>>&I){
 I.clear();
 for(int s=0;s<int(A.size());s++)for(int t=s+1;t<int(A.size());t++)
  for(int h=0;h<3;h++)if(A[s][h]==A[t][h])I.push_back({s,t,h});
 return I.size();
}
void flip(Alg&A,const array<int,3>&J,bool rev){
 auto [i,j,h]=J;if(rev)swap(i,j);int u=(h+1)%3,v=(h+2)%3;
 A[i][u]^=A[j][u];A[j][v]^=A[i][v];
 // Tidy only if the two touched terms hit a zero/merge.
 for(int p: {i,j})for(int q=0;q<int(A.size());q++)if(q!=p){
   int a=0;for(int k=0;k<3;k++)a+=A[p][k]==A[q][k];
   if(a>=2){tidy(A);return;}
 }
}
B mix(B w){w^=w>>30;w*=0xbf58476d1ce4e5b9ull;w^=w>>27;w*=0x94d049bb133111ebull;return w^(w>>31);}
B scheme_hash(const Alg&A){B y=0;for(auto t:A)y+=mix(B(t[0])+(B(t[1])<<8)+(B(t[2])<<18));return y;}
struct Chart {Quot Q;Alg seed;vector<array<int,3>> ms;int start=-1;Chart(const Alg&A,int h,U g):Q(A,h,g){seed=Q.shrink(A);tidy(seed);moves(seed,ms);}};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==33);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int sol=stoi(argv[1]),budget=stoi(argv[2]),limit=stoi(argv[3]),rng=stoi(argv[4]);auto A=S[sol];vector<Chart> C;
 for(int h=0;h<3;h++){
  unordered_set<U>seen;for(auto t:A)if(seen.insert(t[h]).second){C.emplace_back(A,h,t[h]);C.back().start=int(C.size())-1;}}
 sort(C.begin(),C.end(),[](const Chart &a,const Chart&b){
   if(a.seed.size()!=b.seed.size())return a.seed.size()<b.seed.size();
   return a.ms.size()>b.ms.size();
 });
 mt19937 gen(rng);vector<array<int,3>>opt;auto start=chrono::steady_clock::now();
 vector<T>W;
 for(int k=0;k<min(limit,int(C.size()));k++){
  Chart&J=C[k];Alg T=J.seed,best=T;int minRank=T.size(),un=0,steps=0;unordered_set<B>seen;
  for(int j=0;j<=budget;j++){
   B key=scheme_hash(T);if(seen.insert(key).second){
    ++un;bool deep=(j==0||T.size()<int(best.size())||(j%64==0));
    if(lift(T,J.Q,W,deep)){
     cout<<"SUCCESS "<<sol<<" "<<k<<" axis "<<J.Q.h<<" contraction "<<J.Q.g<<" partial "<<T.size()<<" rank "<<W.size()<<" step "<<j<<endl;
     for(auto q:W)cout<<q[0]<<" "<<q[1]<<" "<<q[2]<<"\n";return 0;
    }
   }
   if(int(T.size())<minRank){minRank=T.size();best=T;}
   if(j%512==511)T=best;
   if(!moves(T,opt)){T=best;if(!moves(T,opt))break;}
   flip(T,opt[gen()%opt.size()],gen()&1);steps++;
  }
  cout<<"chart "<<k<<" axis "<<J.Q.h<<" dir "<<J.Q.g<<" init "<<J.seed.size()<<" min "<<minRank<<" start_moves "<<J.ms.size()<<" distinct "<<un<<" steps "<<steps<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
}
