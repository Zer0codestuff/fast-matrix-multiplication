#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using W=uint64_t;using U=uint32_t;
W pack(U x,U y){return W(x)|(W(y)<<32);}
U pp(W a){return U(a);}U nn(W a){return U(a>>32);}
W neg(W a){return pack(nn(a),pp(a));}
W add(W a,W b){
 U p=pp(a),n=nn(a),q=pp(b),m=nn(b),u=~(p|n),v=~(q|m);
 return pack((p&v)|(q&u)|(n&m),(n&v)|(m&u)|(p&q));
}
W one(W a){if(!a)return 0;U bit=1u<<__builtin_ctz(pp(a)|nn(a));return (nn(a)&bit)?neg(a):a;}
int digit(W a,int j){return ((pp(a)>>j)&1)+2*((nn(a)>>j)&1);}
W scale(W w,int k){return k==0?0:(k==1?w:neg(w));}
struct Lin{
 array<W,32> q{};int n=0;
 W rem(W a)const{for(int j=0;j<32&&a;j++)if(q[j]){int k=digit(a,j);if(k)a=add(a,scale(q[j],3-k));}return a;}
 void push(W a){a=one(rem(a));if(a){q[__builtin_ctz(pp(a)|nn(a))]=a;n++;}}
};
int main(){
 int d,b,c;cin>>d>>b>>c;if(b*c>=32||d>7)return 1;
 Lin U0;for(int i=0;i<d;i++){W x;cin>>x;U0.push(x);}if(U0.n!=d)return 1;
 auto lines=[](int n){int all=1;for(int i=0;i<n;i++)all*=3;vector<W> v;for(int z=1;z<all;z++){int g=z;U p=0,m=0;for(int i=0;i<n;i++,g/=3){if(g%3==1)p|=1u<<i;if(g%3==2)m|=1u<<i;}W x=pack(p,m);if(x==one(x))v.push_back(x);}return v;};
 vector<vector<W>> G(1);unordered_map<W,int> ix{{0,0}};vector<W> Z{0};
 for(auto y:lines(b))for(auto z:lines(c)){W a=0;for(int i=0;i<b;i++)for(int j=0;j<c;j++){int k=digit(y,i)*digit(z,j)%3;if(k)a|=W(1)<<(i*c+j+(k==2?32:0));}
  W r=one(U0.rem(a));auto w=ix.find(r);int id;
  if(w==ix.end()){id=G.size();G.emplace_back();Z.push_back(r);ix[r]=id;}else id=w->second;G[id].push_back(a);
 }
 unsigned long long tried=0,eligible=0;int maxrank=0,maxatoms=0;
 auto check=[&](array<int,4> tag,int count,int k){
  int sz=G[0].size();for(int i=0;i<count;i++)sz+=G[tag[i]].size();maxatoms=max(sz,maxatoms);
  if(sz<d+k)return false;eligible++;Lin V;vector<W> basis;
  auto visit=[&](int h){for(auto x:G[h]){int nr=V.n;V.push(x);if(V.n>nr)basis.push_back(x);}};
  visit(0);for(int i=0;i<count;i++)visit(tag[i]);maxrank=max(maxrank,V.n);
  if(V.n==d+k){cout<<"WIN";for(W x:basis)cout<<" "<<x;cout<<"\n";return true;}return false;
 };
 if(check({},0,0))return 0;
 for(unsigned i=1;i<Z.size();i++){if(check({int(i)},1,1))return 0;}
 if(d<6)for(unsigned i=1;i<Z.size();i++)for(unsigned j=i+1;j<Z.size();j++){
  tried++;array<int,4> id={int(i),int(j),0,0};int k=2;W x=Z[i],y=Z[j];
  for(W z:{one(add(x,y)),one(add(x,neg(y)))}){auto it=ix.find(z);if(it!=ix.end())id[k++]=it->second;}
  if(check(id,k,2))return 0;
 }
 cout<<"NO dimension "<<d<<" projective_cosets "<<Z.size()-1<<" zero_coset_atoms "<<G[0].size()<<" generator_pairs "<<tried<<" eligible "<<eligible<<" max_atoms "<<maxatoms<<" max_rank_on_eligible "<<maxrank<<"\n";
}
