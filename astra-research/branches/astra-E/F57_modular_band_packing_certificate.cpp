#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <chrono>
#include <cassert>
using namespace std;
constexpr int P=65521,S=22;
using V=array<int,S>;
struct Basis{array<V,S> a={};int r=0;uint32_t m=0;};
int Inv[P],dim,cap,n,best;uint64_t nodes=0,bmask=0;bool stop=false;vector<int>w;vector<V>rows;vector<int>suf;
long st_ms;chrono::steady_clock::time_point start_time;
int red(Basis const&B,V &v){
 for(int j=0;j<dim;j++)if(v[j]){
  if(!(B.m>>j&1))return j;
  int x=v[j];v[j]=0;for(int k=j+1;k<dim;k++)v[k]=(v[k]+uint64_t(P-x)*B.a[j][k])%P;
 }
 return -1;
}
int quot(Basis const&B,V &v){
 for(int j=0;j<dim;j++)if(v[j]&&(B.m>>j&1)){
    int x=v[j];v[j]=0;for(int k=j+1;k<dim;k++)v[k]=(v[k]+uint64_t(P-x)*B.a[j][k])%P;
 }
 for(int j=0;j<dim;j++)if(v[j])return j;return -1;
}
void add(Basis&B,V v,int j){
 int t=Inv[v[j]];for(int i=j;i<dim;i++)v[i]=uint64_t(v[i])*t%P;B.a[j]=v;B.m|=1u<<j;B.r++;
}
int upper(Basis const&B,int at,int cash, uint64_t &free){
 int d=cap-B.r;vector<Basis>sets;vector<int> cnt;
 for(int i=at;i<n;i++){
   V v=rows[i];int z=quot(B,v);if(z<0){cash+=w[i];free|=uint64_t(1)<<i;continue;}
   if(!d)continue;
   bool ok=false;for(int j=0;j<(int)sets.size();j++){
      V q=v;int k=red(sets[j],q);if(k<0)continue;add(sets[j],q,k);if(cnt[j]++<d)cash+=w[i];ok=true;break;
   }
   if(!ok){Basis X;add(X,v,z);sets.push_back(X);cnt.push_back(1);cash+=w[i];}
 }
 return cash;
}
void dfs(Basis const&B,int at,int s,uint64_t m){
 if(stop||s+suf[at]<=best)return;
 if(++nodes%8192==0&&chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-start_time).count()>st_ms){stop=true;return;}
 if(s>best){best=s;bmask=m;}
 if(at==n)return;
 if(B.r==cap){int k=upper(B,at,s,m);if(k>best){best=k;bmask=m;}return;}
 // Every greedy quotient basis is independent; at most cap-B.r of its columns can be retained.
 if(n-at>7){uint64_t f=0;if(upper(B,at,s,f)<=best)return;}
 V v=rows[at];int j=red(B,v);
 if(j<0){dfs(B,at+1,s+w[at],m|(uint64_t(1)<<at));return;}
 Basis T=B;add(T,v,j);dfs(T,at+1,s+w[at],m|(uint64_t(1)<<at));dfs(B,at+1,s,m);
}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);Inv[1]=1;for(int j=2;j<P;j++)Inv[j]=(P-uint64_t(P/j)*Inv[P%j]%P)%P;int C;cin>>C;
 for(int c=0;c<C;c++){
  cin>>dim>>n>>cap>>best>>st_ms;rows.resize(n);w.resize(n);suf.resize(n+1);suf[n]=0;assert(n<=63);Basis M;
  for(int j=0;j<n;j++){cin>>w[j];for(int i=0;i<dim;i++){int64_t x;cin>>x;x%=P;if(x<0)x+=P;rows[j][i]=x;}V v=rows[j];int i=red(M,v);if(i>=0)add(M,v,i);}
  for(int j=n-1;j>=0;j--)suf[j]=suf[j+1]+w[j];
  nodes=0;stop=false;bmask=0;start_time=chrono::steady_clock::now();dfs(Basis{},0,0,0);cout<<c<<" "<<M.r<<" "<<best<<" "<<nodes<<" "<<bmask<<" "<<stop<<"\n"<<flush;
 }
}
