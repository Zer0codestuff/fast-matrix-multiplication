// Exact search of all triples of normalized first-neighbor 3-adic lattices.
#include <array>
#include <vector>
#include <map>
#include <queue>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <cassert>
#include <climits>
using namespace std;
using u64=uint64_t;
struct Space{
 array<uint8_t,81> contains{}; vector<int> basis;
};
using Key=array<u64,2>;
using V=array<int,4>;
int mod3(int x){int r=x%3;return r<0?r+3:r;}
V dec(int x){V a{};for(int & v:a){v=x%3;x/=3;}return a;}
int enc(const V &v){return mod3(v[0])+3*mod3(v[1])+9*mod3(v[2])+27*mod3(v[3]);}
int sumcode(int a,int b,int k){
 V x=dec(a),y=dec(b);for(int i=0;i<4;i++)x[i]+=k*y[i];return enc(x);
}
Key key(const Space &S){
 Key k{0,0};for(int i=0;i<81;i++)if(S.contains[i])k[i/64]|=u64(1)<<(i%64);return k;
}
vector<Space> spaces(){
 Space z;z.contains[0]=1;vector<Space> ret{z};
 map<Key,int> seen{{key(z),0}};
 for(unsigned i=0;i<ret.size();i++){
    Space cur=ret[i];
    for(int v=1;v<81;v++)if(!cur.contains[v]){
      Space s=cur;s.basis.push_back(v);
      for(int u=0;u<81;u++)if(cur.contains[u])
        for(int k: {1,2})s.contains[sumcode(u,v,k)]=1;
      Key k=key(s);
      if(!seen.count(k)){seen[k]=ret.size();ret.push_back(s);}
    }
 }
 assert(ret.size()==212);
 return ret;
}
V image(const array<int,16>& M,const V &x){
 V v{};for(int i=0;i<4;i++)for(int j=0;j<4;j++)v[i]+=M[4*i+j]*x[j];return v;
}
struct Info{
 array<int,4> full;
 vector<int> tv;
 vector<int> tv_div3;
 bool all_t_zero;
};
Info setup(const array<int,16>&M,const Space &S){
 Info r; r.all_t_zero=true;
 for(int i=0,n=1;i<4;i++,n*=3)r.full[i]=enc(image(M,dec(n)));
 for(int u:S.basis){
  V w=image(M,dec(u));int x=enc(w);
  r.tv.push_back(x);if(x)r.all_t_zero=false;
  else{for(int &v:w)v/=3;r.tv_div3.push_back(enc(w));}
 }
 return r;
}
int val(const Info &M,const Space &S){
 for(int x:M.tv)if(!S.contains[x])return -1;
 if(!M.all_t_zero)return 0;
 for(int x:M.full)if(!S.contains[x])return 0;
 for(int x:M.tv_div3)if(!S.contains[x])return 0;
 return 1;
}
struct Edge{u64 neg=0,pos=0;};
void outspace(int id,const Space &S){
 cout<<id;
 for(int u:S.basis)cout<<' '<<u;
 cout<<'\n';
}
int main(){
 vector<Space> S=spaces();int n=S.size();
 array<vector<Edge>,3> E;for(auto &u:E)u.resize(n*n);
 array<u64,7> weight{};
 for(int t=0;t<50;t++){
  int w;cin>>w;assert(cin.good()&&-3<=w&&w<=3);weight[w+3]|=u64(1)<<t;
  for(int m=0;m<3;m++){
   array<int,16>M;for(int &v:M)cin>>v;
   for(int right=0;right<n;right++){
    const Info r=setup(M,S[right]);
    for(int left=0;left<n;left++){
     const int b=val(r,S[left]);
     Edge &edge=E[m][left*n+right];
     if(b<0)edge.neg|=u64(1)<<t;
     if(b>0)edge.pos|=u64(1)<<t;
    }
   }
  }
 }
 cerr << "precomputed " << 3*n*n << " edges\n";
 long long tries=0,good=0;
 int best=51;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
   const Edge a=E[0][i*n+j],b=E[1][j*n+k],c=E[2][k*n+i];
   u64 mn=a.neg|b.neg|c.neg,mp=a.pos|b.pos|c.pos;
   u64 mn2=(a.neg&b.neg)|(a.neg&c.neg)|(b.neg&c.neg),mp2=(a.pos&b.pos)|(a.pos&c.pos)|(b.pos&c.pos);
   u64 mn3=a.neg&b.neg&c.neg,mp3=a.pos&b.pos&c.pos;
   u64 bad = ((weight[0])&~mp3)|((weight[1])&~(mp2&~mn))|((weight[2])&~((mp&~mn)|mp2));
   bad|=(weight[3]&(mn2|(mn&~mp)))|(weight[4]&mn2&~mp)|(weight[5]&mn3);
   int f=__builtin_popcountll(bad);tries++;
   if(f<best){
      best=f;
      cout<<"record "<<best<<' '<<bad<<' '<<tries<<'\n';outspace(i,S[i]);outspace(j,S[j]);outspace(k,S[k]);
      cout.flush();
   }
   if(!bad)good++;
 }
 cout<<"total "<<tries<<" good "<<good<<" best "<<best<<"\n";
}
