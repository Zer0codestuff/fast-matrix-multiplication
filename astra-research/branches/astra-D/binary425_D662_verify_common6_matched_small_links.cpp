#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using U=uint32_t;
struct E{array<U,20>P{},Q{};int r=0;
 void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}
 pair<U,U>solve(U a)const{U r=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,r};a^=P[j],r^=Q[j];}return {0,r};}
};
U dy(U a,U b){U z=0;for(U i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
using T=array<U,6>;
T renorm(const T&x,const T&Order,U n){
 E F;T A{};for(U i=0;i<n;i++){
  auto[z,c]=F.solve(x[Order[i]]);if(z){U d=1u<<F.r;F.ins(z,c^d);c=d;}A[i]=c;
 }
 return A;
}
bool canon(const T&A,U n){
 T p{0,1,2,3,4,5};
 do{if(renorm(A,p,n)<A)return false;}while(next_permutation(p.begin(),p.begin()+n));
 return true;
}
vector<T> letters(U n,U k,bool can){
 vector<T>R;T A{};
 auto rec=[&](auto&&f,U i,U d)->void{
  if(i==n){if(d==k&&(!can||canon(A,n)))R.push_back(A);return;}
  if(d+n-i<k)return;
  for(U a=1;a<=(1u<<d);a++)if(a<(1u<<d)||d<k){A[i]=a;f(f,i+1,d+(a==(1u<<d)));}
 };
 rec(rec,0,0);return R;
}
int main(int argc,char**argv){
 const U n=6,a=stoi(argv[1]),b=4;
 auto A=letters(n,a,true),B=letters(n,b,false);
 uint64_t full=0,all=0,dense=0,corners=0,avail=0,local=0,success=0,both=0,rawpair=0,disjointpair=0;
 for(auto p:A)for(auto q:B){
  E P,F;for(U i=0;i<n;i++)P.ins(dy(p[i],q[i])),F.ins(dy(p[i],q[i]),1u<<i);
  if(P.r!=6)continue;++full;vector<array<U,3>>atom;
  for(U aa=1;aa<(1u<<a);aa++)for(U bb=1;bb<(1u<<b);bb++){
   auto[z,f]=F.solve(dy(aa,bb));if(!z)atom.push_back({aa,bb,f});
  }
  for(U f=1;f<(1u<<n);f++)for(U g=1;g<(1u<<n);g++)if(f!=g){
   E K;array<U,4>X{},Y{};array<vector<array<U,2>>,4>M;
   for(auto[u,v,z]:atom){
    U r=__builtin_parity(f&z)|(__builtin_parity(g&z)<<1);
    if(!r)K.ins(dy(u,v));else X[r]|=1u<<u,Y[r]|=1u<<v,M[r].push_back({u,v});
   }
   if(K.r!=4||!X[1]||!X[2]||!X[3])continue;++all;
   if(__builtin_popcount(X[1])<2||__builtin_popcount(Y[1])<2)continue;++dense;
   bool pos=false;
   for(U u=X[1];u;u&=u-1)for(U v=Y[1];v;v&=v-1){
    const U aa=__builtin_ctz(u),bb=__builtin_ctz(v),x=dy(aa,bb);
    if(!P.solve(x).first)continue;++corners;
    U z=0;for(auto[aaa,bbb]:M[1])if(aa==aaa&&bb!=bbb){z=dy(aaa,bbb);break;}assert(z);
    E S=K,T=P;S.ins(x^z);T.ins(x);assert(S.r==5&&T.r==7);
    vector<array<U,2>>D[4];
    for(U r:{1u,3u})for(auto [aaa,bbb]:M[r])if(aa!=aaa&&bb!=bbb){
     const U y=dy(aa^aaa,bb^bbb),d=dy(aa^aaa,bb);
     if(T.solve(y).first)D[r].push_back({y,d});
    }
    if(D[3].empty())continue;++avail;
    auto span=[](const E&F){
     vector<U>V{0};for(U z:F.P)if(z){U n=V.size();for(U i=0;i<n;i++)V.push_back(V[i]^z);}
     sort(V.begin(),V.end());return V;
    };
    const auto R=span(S),U0=span(T);assert(R.size()==32&&U0.size()==128);
    auto has=[](const vector<U>&V,U x){return binary_search(V.begin(),V.end(),x);};
    bool ok=false, rr=false, dd=false;
    for(auto[y,d]:D[3])for(U r:{1u,3u})for(auto[v,e]:D[r]){
     if(y==v)continue;
     const bool a=!has(R,d)&&!has(R,e)&&!has(R,d^e);
     const bool b=!has(U0,y^v);
     if(a)rr=true;if(b)dd=true;if(a&&b)ok=true;
    }
    rawpair+=rr;disjointpair+=dd;
    if(ok){++local;pos=true;if(__builtin_popcount(X[2])>1)++both;}
   }
   if(pos)++success;
  }
 }
 cout<<"SUMMARY Awidth "<<a<<" Bwidth "<<b<<" full "<<full<<" labels_all3 "<<all<<" p_bivariant "<<dense<<" literal_corners "<<corners<<" eligible_third_flag "<<avail<<" pass_local "<<local<<" valid_label_positions "<<success<<" also_q_Avar "<<both<<" raw_pair_only "<<rawpair<<" direct_pair_only "<<disjointpair<<endl;
}
