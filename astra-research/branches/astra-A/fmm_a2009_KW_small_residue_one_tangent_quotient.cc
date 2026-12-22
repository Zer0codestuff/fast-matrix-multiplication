#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <unordered_map>
#include <algorithm>
using namespace std;
using U=uint64_t;
struct A {int b,c;U z;};
struct E {
 array<U,64>d{};int n=0;
 U clear(U y) const {while(y){int j=63-__builtin_clzll(y);if(!d[j])break;y^=d[j];}return y;}
 U proj(U y) const{for(int j=63;j>=0;j--)if(d[j]&&((y>>j)&1))y^=d[j];return y;}
 bool add(U y){y=clear(y);if(!y)return false;int j=63-__builtin_clzll(y);d[j]=y;n++;return true;}
};
int main(){
 int n,m,k,r;
 while(cin>>n>>m>>k>>r){
  if(m*k>63||m>12||k>12)return 2;
  E W;vector<U>F(n);
  for(auto &x:F){cin>>x;W.add(x);}
  int s=r-W.n;
  if(s<0||s>2)return 3;
  unordered_map<U,vector<A>>H;H.reserve(((1ULL<<m)-1)*((1ULL<<k)-1)+1);
  for(int b=1;b<(1<<m);b++)for(int c=1;c<(1<<k);c++){
   U w=0;for(int u=b;u;u&=u-1)w|=U(c)<<(k*__builtin_ctz(u));
   H[W.proj(w)].push_back({b,c,w});
  }
  auto &N=H[0];vector<U>X;int big=0;
  for(auto &[x,V]:H)if(x){X.push_back(x);big=max(big,int(V.size()));}
  vector<A>win;int count=0,maxcols=0;uint64_t examined=0,critical=0,ports=0;
  auto go=[&](U x,U y,int d)->bool{
   size_t cols=N.size();array<const vector<A>*,4>Q{&N,nullptr,nullptr,nullptr};
   if(d){Q[1]=&H[x];cols+=Q[1]->size();}
   if(d==2){
    Q[2]=&H[y];cols+=Q[2]->size();
    auto it=H.find(x^y);if(it!=H.end()){Q[3]=&it->second;cols+=Q[3]->size();}
   }
   maxcols=max(maxcols,(int)cols);
   if(cols<size_t(W.n+d-1))return false;
   examined++;
   E E0;vector<A>Z,Pts;
   for(auto *L:Q)if(L)for(A a:*L){Pts.push_back(a);if(E0.add(a.z))Z.push_back(a);}
   if(E0.n<W.n+d-1)return false;
   if(E0.n>=W.n+d){
    cerr<<"BINARY DIRECT CANDIDATE: must resolve separately\n";exit(2);
   }
   critical++;
   for(A t:Pts){
    ports++;
    E E1=E0;
    for(int i=0;i<m;i++)E1.add(U(t.c)<<(i*k));
    for(int j=0;j<k;j++){
     U y=0;for(int u=t.b;u;u&=u-1)y^=U(1)<<(k*__builtin_ctz(u)+j);
     E1.add(y);
    }
    bool ok=true;
    for(U x:F)if(E1.clear(x)){ok=false;break;}
    if(ok){count++;win=Z;win.push_back(t);return true;}
   }
   return false;
  };
  if(!go(0,0,0)&&s>=1){
   for(U x:X)if(go(x,0,1))break;
  }
  if(win.empty()&&s==2){
   // Any feasible 2-plane has <=3 occupied ray buckets, so one is heavy.
   int heavy=max(1,(W.n+1-int(N.size())+2)/3);
   for(U x:X){
    if(int(H[x].size())<heavy)continue;
    if(N.size()+H[x].size()+2*big<size_t(W.n+1))continue;
    for(U y:X)if(x!=y){
     if(int(H[y].size())>=heavy&&y<x)continue;
     if(go(x,y,2))break;
    }
    if(!win.empty())break;
   }
  }
  cout<<W.n<<" "<<s<<" "<<N.size()<<" "<<X.size()<<" "<<big<<" "<<maxcols<<" "<<examined<<" "<<critical<<" "<<ports<<" "<<win.size()<<"\n";
  for(A a:win)cout<<a.b<<" "<<a.c<<" "<<a.z<<"\n";
 }
}
