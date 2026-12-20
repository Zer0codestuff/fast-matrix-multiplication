#define D377_LIBRARY
#include "binary425_D377_w8_B3_exact_selected_lift_constraints.cpp"
struct SmallRaw{
 array<U,20>E{};int r=0;
 bool insert(U x){for(;x;){int i=31-__builtin_clz(x);if(E[i])x^=E[i];else{E[i]=x;++r;return true;}}return false;}
 U specialized(U projected) const{
  // Project native 5-column echelon basis to 2-column outer quotient by explicit reconstruction.
  array<U,8>P{},R{};
  for(U x:E)if(x){U y=0;for(int u=0;u<4;u++)y|=(x>>(5*u+3)&3)<<(2*u);
   while(y){int j=31-__builtin_clz(y);if(P[j])y^=P[j],x^=R[j];else{P[j]=y;R[j]=x;break;}}
  }
  U x=0;while(projected){int j=31-__builtin_clz(projected);if(!P[j])return 0;projected^=P[j];x^=R[j];}return x;
 }
};
struct Direct{
 const vector<H>&S;int side;U ghost,X;uint64_t nodes=0;
 bool dfs(int i,SmallRaw p,SmallRaw q,E pp,E qp){
  ++nodes;
  if(i==8){
   if(side>=0)return true;
   U raw=p.specialized(X);if(!raw)return false;
   U a=0,b=0;for(int u=0;u<4;u++)if(U d=raw>>(5*u)&31){if(b&&b!=d)return false;b=d;a|=1u<<u;}return a&&b;
  }
  const auto&t=S[i];U x=pm(t.a,t.t,2),y=pm(t.b,t.t,2);
  if(side<0){pp.ins(x);pp.ins(y);}else pp.ins(x),qp.ins(y);
  const int bound=i<2?1:8;
  for(int z=0;z<bound;z++){
   auto a=p,b=q;a.insert(pm(t.a,U(z)|(t.t<<3),5));
   U w=pm(t.b,(U(z)^t.v)|(t.t<<3),5);
   if(side<0){a.insert(w);if(a.r!=int(pp.r))continue;}
   else{b.insert(w);if(a.r!=int(pp.r)+(side==0)||b.r!=int(qp.r)+(side==1))continue;}
   if(dfs(i+1,a,b,pp,qp))return true;
  }
  return false;
 }
 bool check(){SmallRaw A,B;if(side>=0)(side?B:A).insert(ghost);return dfs(0,A,B,{},{});}
};
struct FullAudit{
 Exact&E0;uint64_t nodes=0,selection=0,choices=0,passed=0;
 void finish(){
  ++selection;const auto&S=E0.S;int l=0,r=0;struct SmallRaw x,y;E X,Y;
  for(auto h:S){X.ins(pm(h.a,h.t,2));Y.ins(pm(h.b,h.t,2));}l=X.r;r=Y.r;
  if(E0.sing<0){U z=pm(E0.xA,E0.xT,2);if(l<4||r<4||X.rem(z)||Y.rem(z))return;
   Direct D{S,-1,0,z};++choices;passed+=D.check();nodes+=D.nodes;return;
  }
  for(int f=0;f<2;f++)if(E0.sing==2||E0.sing==f){if((f?r:l)<3||(f?l:r)<4)continue;for(int k=0;k<4;k++){
    U g=pm(E0.F.a[k],E0.F.b[k],5);Direct D{S,f,g,0};++choices;passed+=D.check();nodes+=D.nodes;
  }}
 }
 void dfs(int k,E Z){
  if(k==4){finish();return;}
  for(size_t i=0;i<E0.D[k].size();i++)for(size_t j=i+1;j<E0.D[k].size();j++){
   auto x=E0.D[k][i],y=E0.D[k][j];if(x.t==y.t)continue;
   auto J=Z;if(!J.ins(x.z)||!J.ins(y.z))continue;
   E0.S.push_back(x);E0.S.push_back(y);dfs(k+1,J);E0.S.pop_back();E0.S.pop_back();
  }
 }
};
int main(int argc,char**argv){
 string mode=argv[1];const unsigned per=atoi(argv[2]);int da=mode[0]-'0',db=mode[1]-'0',need=mode[2]-'0';
 vector<Sub>A,B;vector<U>V;for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(pm(a,b,2));
 gen(A,V,da);if(da==db)B=A;else gen(B,V,db);
 array<C,3>F{C({1,2,4,8}),C({1,2,3,4}),C({1,2,4,7})};
 string l;uint64_t n=0,s=0,c=0,p=0;array<unsigned,3>count{};
 while(getline(cin,l)){
  if(!l.starts_with("PASS "))continue;
  istringstream I(l.substr(5));int k,i,j,f;I>>k>>i>>j>>f;assert(I);if(count[k]>=per)continue;++count[k];
  const auto&X=f?B[j]:A[i];const auto&Y=f?A[i]:B[j];assert(X.meet(Y)==need);
  int sing=need?-1:da==db?2:f?1:0;Exact E(X,Y,F[k],sing);FullAudit T{E};T.dfs(0,{});n+=T.nodes;s+=T.selection;c+=T.choices;p+=T.passed;
  E.dfs(0,{});assert(E.selections==T.selection);assert(E.rankpass==T.choices);assert(!E.consistent&&!T.passed);
 }
 cout<<"SUMMARY "<<mode<<" charts "<<count[0]<<' '<<count[1]<<' '<<count[2]<<" selections "<<s<<" direct choices "<<c<<" raw nodes "<<n<<" pass "<<p<<endl;
}
