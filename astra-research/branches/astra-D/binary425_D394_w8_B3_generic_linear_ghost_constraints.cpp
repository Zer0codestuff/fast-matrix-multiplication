#define D376_LIBRARY
#include "binary425_D376_w8_B3_weight4_projected_occupancy.cpp"
#include <fstream>
#include <sstream>
struct Form{U a=0,b=0;void add(Form t){a^=t.a;b^=t.b;}};
struct Lin{
 array<Form,27>P{};
 bool add(Form r){while(r.a){int i=31-__builtin_clz(r.a);if(P[i].a)r.add(P[i]);else{P[i]=r;return true;}}return !r.b;}
};
struct H{U a,b,t,u,v,z;};
struct M{U A,T,V,J;}; // left ray, projected column, added low column, variable block
vector<U>rels(const vector<M>&V,int*rank=nullptr){
 array<U,8>P{},Q{};vector<U>R;
 int n=0;
 for(int i=0;i<int(V.size());i++){
  U a=pm(V[i].A,V[i].T,2),b=1u<<i;
  while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++n;break;}}
  if(!a)R.push_back(b);
 }
 if(rank)*rank=n;return R;
}
bool constraints(Lin&L,const vector<M>&V,U ghost){
 for(U m:rels(V)){
  array<Form,12>Z{};
  for(U w=m;w;w&=w-1){const auto&h=V[__builtin_ctz(w)];for(int i=0;i<4;i++)if(h.A>>i&1)for(int j=0;j<3;j++){
   auto& f=Z[3*i+j];f.add({1u<<(3*h.J+j),h.V>>j&1});
  }}
  int pivot=ghost?__builtin_ctz(ghost):-1;
  for(int i=0;i<12;i++)if(i!=pivot){auto f=Z[i];if(ghost>>i&1)f.add(Z[pivot]);if(!L.add(f))return false;}
 }
 return true;
}
struct Exact{
 const Sub&A;const Sub&B;const C&F;
 int sing; // −1 common projected intersection; else 0/1 is the side with a known kernel line, 2 tests both
 array<vector<H>,4>D;
 vector<H>S;
 uint64_t selections=0,rankpass=0,consistent=0;
 U xA=0,xT=0;
 Exact(const Sub&a,const Sub&b,const C&f,int sc):A(a),B(b),F(f),sing(sc){
  for(int k=0;k<4;k++)for(int j=0;j<3;j++)for(U p=A.P[j];p;p&=p-1){U a0=__builtin_ctz(p),a1=a0^F.a[k];if((B.P[j]>>a1&1)&&F.Z[k][a0])D[k].push_back({a0,a1,U(j+1),F.a[k],F.b[k],F.Z[k][a0]});}
  
 }
 bool finish(){
  ++selections;vector<M>L,R;
  for(int k=0;k<8;k++){auto h=S[k];L.push_back({h.a,h.t,0,U(k)});R.push_back({h.b,h.t,h.v,U(k)});}
  int left=0,right=0;rels(L,&left);rels(R,&right);
  Lin J;
  // The initial two highs have distinct nonzero projected rows; an allowed physical shear kills their two low parts.
  for(int j=0;j<6;j++)assert(J.add({1u<<j,0}));
  if(sing<0){
   if(left<4||right<4)return false;
   if(!constraints(J,L,0)||!constraints(J,R,0))return false;
   L.insert(L.end(),R.begin(),R.end());int combined=0;rels(L,&combined);
   if(left+right-combined!=1)return false;
   for(int f=0;f<16;f++){
    U g=0;for(int z=0;z<4;z++)if(f>>z&1)g^=pm(F.a[z],F.b[z],3);
    auto J0=J;++rankpass;
    if(!constraints(J0,L,g))continue;
    ++consistent;
   }
   return consistent!=0;
  }
  bool any=false;
  for(int side=0;side<2;side++)if(sing==2||sing==side){
   const int rk=side?right:left,other=side?left:right;
   if(rk<3||other<4)continue;
   for(int i=1;i<16;i++){
    auto J0=J;U g=0;for(int z=0;z<4;z++)if(i>>z&1)g^=pm(F.a[z],F.b[z],3);
    ++rankpass;
    if(!constraints(J0,L,side==0?g:0)||!constraints(J0,R,side==1?g:0))continue;
    ++consistent;any=true;
   }
  }
  return any;
 }
 bool dfs(int k,E Z){
  if(k==4)return finish();
  bool found=false;
  for(size_t i=0;i<D[k].size();i++)for(size_t j=i+1;j<D[k].size();j++){
   auto x=D[k][i],y=D[k][j];if(x.t==y.t)continue;
   auto J=Z;if(!J.ins(x.z)||!J.ins(y.z))continue;
   S.push_back(x);S.push_back(y);found|=dfs(k+1,J);S.pop_back();S.pop_back();
  }
  return found;
 }
};
#ifndef D377_LIBRARY
int main(int argc,char**argv){
 string mode=argv[1];int da=mode[0]-'0',db=mode[1]-'0',need=mode[2]-'0';
 int lo=atoi(argv[2]),hi=atoi(argv[3]);vector<Sub>A,B;vector<U>V;
 for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 gen(A,V,da);if(da==db)B=A;else gen(B,V,db);
 array<C,3>F{C({1,2,4,8}),C({1,2,3,4}),C({1,2,4,7})};
 string l;uint64_t total=0;array<uint64_t,3>s{},g{},p{},q{};
 while(getline(cin,l)){
  if(!l.starts_with("PASS "))continue;
  istringstream I(l.substr(5));int k,i,j,f;I>>k>>i>>j>>f;assert(I);if(++total<=U(lo)||total>U(hi))continue;
  const auto&X=f?B[j]:A[i];const auto&Y=f?A[i]:B[j];assert(X.meet(Y)==need);
  int sing=need?-1:da==db?2:f?1:0;
  Exact E(X,Y,F[k],sing);bool saw=E.dfs(0,{});s[k]+=E.selections;g[k]+=E.rankpass;p[k]+=E.consistent;
  if(saw){++q[k];cout<<"LIFT_RELAX "<<k<<' '<<i<<' '<<j<<' '<<f<<" cons "<<E.consistent<<'\n';}
 }
 cout<<"SUMMARY "<<mode<<" inputs "<<total;
 for(int k=0;k<3;k++)cout<<" case "<<k<<' '<<s[k]<<' '<<g[k]<<' '<<p[k]<<' '<<q[k];cout<<endl;
}

#endif
