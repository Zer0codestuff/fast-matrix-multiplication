#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using V=uint64_t;
const V U=(1ull<<24)-1;
V make(V pos,V neg){return pos|(neg<<24);}
V neg(V x){return make(x>>24,x&U);}
V add(V x,V y){
  V a=x&U,b=x>>24,c=y&U,d=y>>24,e=U^(a|b),f=U^(c|d);
  return make((e&c)|(a&f)|(b&d),(e&d)|(b&f)|(a&c));
}
int low(V x){return __builtin_ctzll((x&U)|(x>>24));}
V scale(V x){return x&&((x>>low(x))&1u)==0?neg(x):x;}
struct Solve{
  array<V,24> a{};
  int n=0;
  V drop(V x){
    for(int k=0;k<24;++k) if(a[k]){
      if((x>>k)&1u)x=add(x,neg(a[k]));
      else if((x>>(k+24))&1u)x=add(x,a[k]);
    }
    return x;
  }
  void insert(V x){
    x=drop(x);if(x){a[low(x)]=scale(x);++n;}
  }
};
vector<vector<int>> rays(int n) {
  vector<vector<int>> R;
  int lim=1;for(int j=0;j<n;++j)lim*=3;
  for(int z=1;z<lim;++z) {
    int a=z;vector<int> W;
    for(int j=0;j<n;++j){W.push_back(a%3);a/=3;}
    if(*find_if(W.begin(),W.end(),[](int c){return c!=0;})==1)R.push_back(W);
  }
  return R;
}
int main(){
 vector<V> DD;
 for(const auto&A:rays(6))for(const auto&B:rays(4)){
   V x=0,y=0;
   for(int i=0;i<6;++i)for(int j=0;j<4;++j){
     int q=(A[i]*B[j])%3;
     if(q==1)x|=1ull<<(4*i+j);
     if(q==2)y|=1ull<<(4*i+j);
   }
   DD.push_back(make(x,y));
 }
 int s,t,n;
 while(cin>>s>>t>>n){
   Solve K;while(n--){V u,v;cin>>u>>v;K.insert(make(u,v));}
   if(K.n!=7)return 2;
   unordered_map<V,vector<V>> look;look.reserve(15200);
   for(V r:DD)look[scale(K.drop(r))].push_back(r);
   auto nil=look[0];if(nil.size()+4>=9)return 3;
   vector<V>L,H;for(auto &z:look)if(z.first){L.push_back(z.first);if(z.second.size()>1)H.push_back(z.first);}
   auto occ=[&](V x){auto i=look.find(x);return i==look.end()?0:i->second.size();};
   long cnt=0,ample=0;int mx=0,one=0;
   for(V x:L){
     Solve V0;for(V a:nil)V0.insert(a);for(V a:look[x])V0.insert(a);one=max(one,V0.n);
   }
   for(V x:H)for(V y:L)if(x!=y){
      V a=scale(add(x,y)),b=scale(add(x,neg(y)));
      array<V,4> T={x,y,a,b};sort(T.begin(),T.end());
      V x0=0,y0=0;
      for(V z:T)if(occ(z)>1){x0=z;break;}
      if(x0!=x)continue;
      for(V z:T)if(z!=x&&occ(z)){y0=z;break;}
      if(y0!=y)continue;
      ++cnt;
      if(nil.size()+occ(x)+occ(y)+occ(a)+occ(b)<9)continue;
      ++ample;Solve V0;for(V w:nil)V0.insert(w);
      for(V z:T){auto i=look.find(z);if(i!=look.end())for(V w:i->second)V0.insert(w);}
      mx=max(mx,V0.n);
   }
   cout<<s<<" "<<t<<" "<<look.size()-1<<" "<<H.size()<<" "<<cnt<<" "<<ample<<" "<<mx<<" "<<one<<endl;
   if(mx>=9||one>=8)return 4;
 }
}
