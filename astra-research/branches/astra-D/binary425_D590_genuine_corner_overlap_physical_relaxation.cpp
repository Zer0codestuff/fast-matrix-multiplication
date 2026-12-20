#define D376_LIBRARY
#include "binary425_D376_w8_B3_weight4_projected_occupancy.cpp"
#include <map>
#include <sstream>
using W=uint64_t;
struct F{W a=0;U b=0;void add(const F&o){a^=o.a;b^=o.b;}};
struct Lin{array<F,48>P{};int r=0;bool add(F x){while(x.a){U j=63-__builtin_clzll(x.a);if(P[j].a)x.add(P[j]);else{P[j]=x;++r;return true;}}return !x.b;}};
struct R{U a,q,i,o;};
struct H{U a,b,q,i,d;};
vector<U> rel(const vector<R>&V){
 array<U,8>P{},Q{};vector<U>B;
 for(U i=0;i<V.size();i++){U x=pm(V[i].a,V[i].q,2),z=1u<<i;while(x){U j=31-__builtin_clz(x);if(P[j])x^=P[j],z^=Q[j];else{P[j]=x;Q[j]=z;break;}}if(!x)B.push_back(z);}
 return B;
}
array<F,12> polys(const vector<R>&V,U T){
 array<F,12>B{};
 for(U z=T;z;z&=z-1){const auto&u=V[__builtin_ctz(z)];
  for(U i=0;i<4;i++)if(u.a>>i&1)for(U j=0;j<3;j++)B[3*i+j].add({1ull<<(3*u.i+j),u.o>>j&1});
 }
 return B;
}
bool one(Lin&L,const vector<R>&V,U g){
 const U p=g?__builtin_ctz(g):12;
 for(U x:rel(V)){
  auto T=polys(V,x);
  for(U i=0;i<12;i++){
   if(i==p)continue;
   if(g>>i&1)T[i].add(T[p]);
   if(!L.add(T[i]))return false;
  }
 }
 return true;
}
bool joint(Lin&L,const vector<R>&A,const vector<R>&B,U phi,bool &used){
 vector<R>V=A;V.insert(V.end(),B.begin(),B.end());U m=(1u<<A.size())-1;used=false;
 for(U x:rel(V)){
  U s=0;for(U y=x&m;y;y&=y-1){const auto&q=A[__builtin_ctz(y)];s^=pm(q.a,q.q,2);}
  if(!s)continue;used=true;
  const auto P=polys(V,x);F Z{0,1};for(U z=phi;z;z&=z-1)Z.add(P[__builtin_ctz(z)]);
  if(!L.add(Z))return false;
 }
 return true;
}
struct St{uint64_t charts=0,sets=0,left=0,right=0,anchor=0,common=0,affine=0,nocommon=0;map<int,uint64_t>H;};
struct Solve{
 const Sub&A,&B;St&S;U ia,ib,g;
 vector<H>V,H0;vector<U>Qa;vector<array<U,3>>M;
 array<U,3>N{};E T;
 Solve(const Sub&A,const Sub&B,St&S,U ia,U ib,U aa, array<U,9>Q):A(A),B(B),S(S),ia(ia),ib(ib),g(pm(aa,2,3)){
  ++S.charts;for(U i=0;i<3;i++)T.ins(pm(1u<<i,1u<<i,3));assert(T.ins(g));
  for(U i=0;i<3;i++)for(U q=1;q<=3;q++)for(U k=Q[3*i+q-1];k;k&=k-1){
   U a=__builtin_ctz(k),b=a^(1u<<i),d=pm(a,1u<<i,3);
   if(T.rem(d))H0.push_back({a,b,q,i,d});
  }
  for(U q=1;q<=3;q++)if(A.P[q-1]>>2&1)Qa.push_back(q);
  for(U q=1;q<=3;q++)for(U as=A.P[q-1];as;as&=as-1)for(U bs=B.P[q-1];bs;bs&=bs-1){
   U a=__builtin_ctz(as),b=__builtin_ctz(bs);if(a!=b)M.push_back({a,b,q});
  }
 }
 void finish(const E&T){
  assert(V.size()==7&&T.r==11);++S.sets;
  U phi=0;for(U k=0;k<12;k++)if(T.rem(1u<<k))phi|=1u<<k;
  vector<R>P,Q;Lin L;U q0=0;
  for(U i=0;i<7;i++){
   auto h=V[i];P.push_back({h.a,h.q,i,0});Q.push_back({h.b,h.q,i,1u<<h.i});
   if(__builtin_popcount(q0)<2&&!(q0>>h.q&1)){
    q0|=1u<<h.q;for(U j=0;j<3;j++)assert(L.add({1ull<<(3*i+j),0}));
   }
  }
  if(!one(L,P,0))return;++S.left;
  if(!one(L,Q,g))return;++S.right;
  for(U q:Qa){
   P.push_back({2,q,7,0});auto R=L;if(one(R,P,0)){
    ++S.anchor;
    for(auto X:M){
     P.push_back({X[0],X[2],8,0});Q.push_back({X[1],X[2],8,0});
     auto Z=R;if(one(Z,P,0)&&one(Z,Q,g)){
      ++S.common;bool used=false;
      if(joint(Z,P,Q,phi,used)){
       ++S.affine;if(!used)++S.nocommon;++S.H[Z.r];
       cout<<"AFF "<<ia<<' '<<ib<<" g "<<g<<" rank "<<Z.r<<" used "<<used<<" A "<<q<<" B "<<X[0]<<' '<<X[1]<<' '<<X[2]<<" highs";
       for(auto a:V)cout<<" ("<<a.a<<','<<a.b<<','<<a.q<<','<<a.i<<')';cout<<'\n';
      }
     }
     P.pop_back();Q.pop_back();
    }
   }P.pop_back();
  }
 }
 void dfs(size_t p,E T){
  if(V.size()==7){if(N[0]==3&&N[1]&&N[1]<=2&&N[2]>=2)finish(T);return;}
  if(H0.size()-p<7-V.size())return;
  E P=T;for(size_t j=p;j<H0.size();j++)P.ins(H0[j].d);if(P.r<11)return;
  for(size_t j=p;j<H0.size();j++){
   auto h=H0[j];if(N[h.i]>=(h.i==1?2:3))continue;
   E R=T;if(!R.ins(h.d))continue;++N[h.i];V.push_back(h);dfs(j+1,R);V.pop_back();--N[h.i];
  }
 }
};
int main(){
 vector<U>V;vector<Sub>A,B;for(U a=1;a<16;a++)for(U q=1;q<=3;q++)V.push_back(pm(a,q,2));
 gen(A,V,5);gen(B,V,4);assert(A.size()==23670&&B.size()==18503);
 string line;St S;
 while(getline(cin,line))if(line.starts_with("PASS ")){
  U a,b,g;string z;array<U,9>Q{};istringstream I(line.substr(5));I>>a>>b>>z>>g>>z;
  for(U&i:Q)I>>i;assert(I);
  Solve G(A[a],B[b],S,a,b,g,Q);G.dfs(0,G.T);
  if(S.charts%512==0)cout<<"progress charts "<<S.charts<<" sets "<<S.sets<<" left "<<S.left<<" right "<<S.right<<" anchor "<<S.anchor<<" common "<<S.common<<" affine "<<S.affine<<" no-common "<<S.nocommon<<endl;
 }
 cout<<"SUMMARY charts "<<S.charts<<" sets "<<S.sets<<" left "<<S.left<<" right "<<S.right<<" anchor "<<S.anchor<<" common "<<S.common<<" affine "<<S.affine<<" no-common "<<S.nocommon;
 for(auto [r,n]:S.H)cout<<" rank "<<r<<' '<<n;cout<<endl;
}
