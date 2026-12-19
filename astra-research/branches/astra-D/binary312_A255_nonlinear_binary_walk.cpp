#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <random>
#include <limits>
#include <tuple>
using namespace std;
using u=uint64_t;
struct H{
 size_t operator()(pair<u,u>v)const{
   u x=v.first^(0x9e3779b97f4a7c15ull*v.second);x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);
 }
};
static u mix(u x){return H()({x,0});}
using T=array<u,3>;
static int D[3]={49,63,63};
u key(const T&t){return mix(t[0]+103)^mix(t[1]+748)^mix(t[2]+9039);}
template<int N> struct B{
 array<u,N>w{};
 B& operator^=(const B&v){for(int i=0;i<N;i++)w[i]^=v.w[i];return *this;}
 int pivot()const{for(int j=N-1;j>=0;j--)if(w[j])return 64*j+63-__builtin_clzll(w[j]);return -1;}
 void set(int j){w[j>>6]|=1ull<<(j&63);}
};
struct PairCheck{
 unordered_map<pair<u,u>,B<6>,H>C[3];
 B<6> raw[3][4096];
 PairCheck(u seed){for(int h=0;h<3;h++)for(int k=0;k<4096;k++)for(int j=0;j<6;j++)raw[h][k].w[j]=mix(seed+=0x9e3779b97f4a7c15ull);}
 const B<6>& get(int h,u a,u b){
   auto p=make_pair(a,b);auto t=C[h].find(p);if(t!=C[h].end())return t->second;
   B<6>S;int d=D[(h+2)%3];
   for(u v=a;v;v^=v&-v)for(u y=b;y;y^=y&-y)S^=raw[h][__builtin_ctzll(v)*d+__builtin_ctzll(y)];
   return C[h].emplace(p,S).first->second;
 }
 bool check(const vector<T>&A,int&axis,B<5>&dep){
   for(int h=0;h<3;h++){
      int i=(h+1)%3,j=(h+2)%3;B<6>G[384]{};B<5>K[384]{};
      for(int k=0;k<(int)A.size();k++){
         B<6>v=get(h,A[k][i],A[k][j]);B<5>w;w.set(k);
         int p;
         while((p=v.pivot())>=0){if(K[p].pivot()<0){G[p]=v;K[p]=w;break;}v^=G[p];w^=K[p];}
         if(p>=0)continue;
         B<64>z;
         for(int g=0;g<5;g++)for(u e=w.w[g];e;e^=e&-e){
            int t=g*64+__builtin_ctzll(e);
            for(u a=A[t][i];a;a^=a&-a)for(u b=A[t][j];b;b^=b&-b){
               int s=__builtin_ctzll(a)*D[j]+__builtin_ctzll(b);
               z.w[s>>6]^=1ull<<(s&63);
            }
         }
         if(z.pivot()<0){axis=h;dep=w;return true;}
      }
   }
   for(int h=0;h<3;h++)if(C[h].size()>250000)C[h].clear();
   return false;
 }
};
struct Group{
 unordered_map<u,vector<int>>G[3];
 unordered_set<unsigned>C;
 static unsigned enc(int h,int p,int q){if(p>q)swap(p,q);return (h<<18)|(p<<9)|q;}
 void remove(int p,const T&t){
   for(int h=0;h<3;h++){
      auto it=G[h].find(t[h]);auto& v=it->second;
      for(int q:v)if(q!=p)C.erase(enc(h,p,q));
      v.erase(find(v.begin(),v.end(),p));
      if(v.empty())G[h].erase(it);
   }
 }
 void add(int p,const T&t){
   for(int h=0;h<3;h++){
      auto&v=G[h][t[h]];
      for(int q:v)C.insert(enc(h,p,q));
      v.push_back(p);
   }
 }
 int best()const{int s=0;for(int h=0;h<3;h++)for(auto&[z,t]:G[h])s=max(s,int(t.size()));return s;}
};
struct M{array<int,3>I{0,0,0};array<T,3>V{};int k=0;int phase=0;};
void regular(int h,int p,int q,const vector<T>&S,vector<M>&M0){
  int i=(h+1)%3,j=(h+2)%3;
  for(int t=0;t<2;t++){
   T a=S[p],b=S[q];
   if(t==0){a[i]^=b[i];b[j]^=a[j];}
   else{b[i]^=a[i];a[j]^=b[j];}
   M0.push_back(M{{p,q,0},{a,b,{}},2,h});
  }
}
void triple(int h,int p,int q,int r,int j,const vector<T>&S,vector<M>&M0){
 int i=3-h-j; // shared h; XOR of other factors j gives r.
 T v=S[r];v[h]^=S[p][h];
 // paired dyad after sum is (B_p+B_r) ⊗ C_r.
 array<int,3> L={p,q,r};
 for(int g=0;g<3;g++){
   array<T,3>Z={S[p],S[q],S[r]};
   Z[g][h]=v[h];Z[g][j]=v[j];
   for(int a=0;a<3;a++)if(a!=g)Z[a][i]^=S[L[g]][i];
   M0.push_back(M{L,Z,3,i});
 }
}
int delta(const M&v,const Group&Q,const vector<T>&S){
 auto score=[](int n){return n*(n-1)*(n-2)/6+8*max(0,n-4);};
 int d=0;
 for(int h=0;h<3;h++){
  u ids[6]{};int ch[6]{},n=0;
  auto put=[&](u x,int c){int j=0;while(j<n&&ids[j]!=x)j++;if(j==n)ids[n++]=x;ch[j]+=c;};
  for(int j=0;j<v.k;j++){put(S[v.I[j]][h],-1);put(v.V[j][h],1);}
  for(int j=0;j<n;j++){
    auto p=Q.G[h].find(ids[j]);int a=p==Q.G[h].end()?0:int(p->second.size());d+=score(a+ch[j])-score(a);
  }
 }
 return d;
}
bool fastdrop(const M&W,const Group&Q,const vector<T>&S){
 auto gone=[&](int i){return i==W.I[0]||i==W.I[1]||(W.k==3&&i==W.I[2]);};
 for(int j=0;j<W.k;j++){
    T a=W.V[j];
    if(!a[0]||!a[1]||!a[2])return true;
    for(int h=0;h<3;h++){
       int i=(h+1)%3;
       for(int k=0;k<j;k++)if(a[h]==W.V[k][h]&&a[i]==W.V[k][i])return true;
       auto v=Q.G[h].find(a[h]);if(v==Q.G[h].end())continue;
       for(int k:v->second)if(!gone(k)&&S[k][i]==a[i])return true;
    }
 }
 return false;
}
int main(int argc,char**argv){
 if(argc<6)return 1;
 size_t iterations=stoull(argv[1]);u seed=stoull(argv[2]);int restart=atoi(argv[3]);
 ofstream out(argv[4]);ofstream sample(argv[5]);mt19937_64 g(seed);
 int n;cin>>n;vector<T>source(n);for(auto&t:source)cin>>t[0]>>t[1]>>t[2];
 vector<T>S=source;Group G;PairCheck P(seed);
 unordered_set<u>seen;
 int best=0;size_t c5=0,iter5=0,moved=0,check=0;
 u hash=0;for(int i=0;i<n;i++){G.add(i,S[i]);hash^=key(S[i]);}
 auto write=[&](ostream&o,int a,const B<5>&k,size_t it){
   o<<it<<' '<<a;for(u v:k.w)o<<' '<<v;o<<'\n';for(T t:S)o<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';o<<flush;
 };
 auto install=[&](const M&m){
   for(int j=0;j<m.k;j++){int i=m.I[j];G.remove(i,S[i]);hash^=key(S[i]);}
   for(int j=0;j<m.k;j++){int i=m.I[j];S[i]=m.V[j];G.add(i,S[i]);hash^=key(S[i]);}
 };
 for(size_t it=0;it<iterations;it++){
   if(it&&it%restart==0){
      S=source;G=Group{};hash=0;
      for(int i=0;i<n;i++){G.add(i,S[i]);hash^=key(S[i]);}
      if(seen.size()>2000000)seen.clear();
   }
   int rep=G.best();
   if(rep>best){best=rep;cerr<<"max multiplicity "<<best<<" at "<<it<<endl;}
   if(rep>=5){iter5++;if(c5<60&&(c5<5||g()%97==0)){
       write(sample,-2,B<5>{},it);c5++;
   }}
   if(it%35==0||rep>5){
      int a;B<5> k;check++;if(P.check(S,a,k)){cerr<<"EXACT PAIRED DROP at "<<it<<" axis "<<a<<endl;write(out,a,k,it);return 0;}
   }
   if(it%10000==0)cerr<<"iter "<<it<<" moved "<<moved<<" bridge "<<iter5<<" pairchecks "<<check<<" memo "<<seen.size()<<endl;
   vector<M>M0;M0.reserve(256);
   for(auto z:G.C){
      int h=z>>18,p=(z>>9)&511,q=z&511;regular(h,p,q,S,M0);
      for(int j=0;j<3;j++)if(h!=j){
          auto k=G.G[j].find(S[p][j]^S[q][j]);if(k==G.G[j].end())continue;
          for(int r:k->second)if(r!=p&&r!=q)triple(h,p,q,r,j,S,M0);
      }
   }
   if(M0.empty())break;
   M*win=nullptr;double score=-1e30;
   for(auto&m:M0){
       if(fastdrop(m,G,S)){
          for(int i=0;i<m.k;i++)S[m.I[i]]=m.V[i];
          cerr<<"LITERAL DROP at "<<it<<" move width "<<m.k<<endl;write(out,-1,B<5>{},it);return 0;
       }
       u z=hash;for(int j=0;j<m.k;j++){z^=key(S[m.I[j]]);z^=key(m.V[j]);}
       if(seen.count(z))continue;
       double r=double(g()%1000000)/1000000;
       double v=r*(it/restart%2?40:10)+delta(m,G,S)*(it/restart%3?1:0.1)+(m.k-2)*1.5;
       if(v>score){score=v;win=&m;}
   }
   if(win){install(*win);seen.insert(hash);moved++;}
 }
 cerr<<"finished max "<<best<<" moved "<<moved<<" high states "<<iter5<<" exported "<<c5<<" check "<<check<<endl;
}
