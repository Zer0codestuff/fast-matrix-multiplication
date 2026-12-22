#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using V=uint64_t;
const V U=(1ull<<24)-1;
V make(V pos,V neg){return pos|(neg<<24);}
int low(V x){return __builtin_ctzll((x&U)|(x>>24));}
int get(V x,int k){return ((x>>k)&1)+2*((x>>(k+24))&1);}
V mul(V x,int a){
 V u=x&U,v=x>>24;
 switch(a){case 0:return 0;case 1:return x;case 2:return make(v,u^v);default:return make(u^v,u);}
}
int inv(int a){return a<=1?a:5-a;}
V norm(V x){return x?mul(x,inv(get(x,low(x)))):0;}
struct Solve{
  array<V,24> a{};int n=0;
  V drop(V x){
    for(int k=0;k<24;++k) if(a[k])x^=mul(a[k],get(x,k));
    return x;
  }
  void insert(V x){x=drop(x);if(x){a[low(x)]=norm(x);++n;}}
};
vector<vector<int>> rays(int n) {
  vector<vector<int>> R;int lim=1<<(2*n);
  for(int z=1;z<lim;++z) {
    int a=z;vector<int> W;
    for(int j=0;j<n;++j){W.push_back(a%4);a/=4;}
    if(*find_if(W.begin(),W.end(),[](int c){return c!=0;})==1)R.push_back(W);
  }
  return R;
}
int main(){
 vector<V> DD;
 int prod[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
 for(const auto&A:rays(6))for(const auto&B:rays(4)){
   V x=0,y=0;
   for(int i=0;i<6;++i)for(int j=0;j<4;++j){
     int q=prod[A[i]][B[j]];
     if(q&1)x|=1ull<<(4*i+j);
     if(q&2)y|=1ull<<(4*i+j);
   }
   DD.push_back(make(x,y));
 }
 int s,t,n;
 auto limit=chrono::steady_clock::now()+chrono::seconds(68);
 while(cin>>s>>t>>n){
   Solve K;while(n--){V u;cin>>u;K.insert(u);}
   if(K.n!=7)return 2;
   unordered_map<V,vector<V>> look;look.reserve(118000);
   for(V r:DD)look[norm(K.drop(r))].push_back(r);
   auto nil=look[0];if(nil.size()+5>=9)return 3;
   vector<V>L,H;for(auto &z:look)if(z.first){L.push_back(z.first);if(z.second.size()>1)H.push_back(z.first);}
   auto occ=[&](V x){auto i=look.find(x);return i==look.end()?0:i->second.size();};
   long cnt=0,ample=0;int mx=0,one=0,done=0,wins=0;
   cout<<"profiles "<<s<<" "<<t<<" "<<look.size()-1<<" "<<H.size()<<endl;
   sort(H.begin(),H.end(),[&](V x,V y){return make_pair(occ(x),x)>make_pair(occ(y),y);});
   for(V x:L){
     Solve V0;for(V a:nil)V0.insert(a);for(V a:look[x])V0.insert(a);one=max(one,V0.n);
   }
   for(V x:H){
     if(chrono::steady_clock::now()>limit)break;
     ++done;
     for(V y:L)if(x!=y){
      array<V,5> T={x,y,norm(x^y),norm(x^mul(y,2)),norm(x^mul(y,3))};sort(T.begin(),T.end());
      V x0=0,y0=0;
      for(V z:T)if(occ(z)>1){x0=z;break;}
      if(x0!=x)continue;
      int total=nil.size();
      for(V z:T){int c=occ(z);total+=c;if(z!=x&&c&&!y0)y0=z;}
      if(y0!=y)continue;
      ++cnt;if(total<9)continue;
      ++ample;Solve V0;for(V w:nil)V0.insert(w);
      for(V z:T){auto i=look.find(z);if(i!=look.end())for(V w:i->second)V0.insert(w);}
      mx=max(mx,V0.n);
      if(V0.n==9){
        cout<<"rank9 "<<s<<" "<<t;for(V u:T)cout<<" "<<u;cout<<endl;
        if(++wins==10)break;
      }
     }
     if(wins>=10)break;
   }
   cout<<s<<" "<<t<<" "<<L.size()<<" "<<H.size()<<" "<<done<<" "<<cnt<<" "<<ample<<" "<<mx<<" "<<one<<" "<<wins<<endl;
   if(chrono::steady_clock::now()>limit)break;
 }
}
