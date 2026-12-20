#define D445_LIBRARY
#include "binary425_D445_nine_highs_with_small_projected_palette.cpp"
#include <sstream>
using L=uint64_t;
struct Form{L f=0;U b=0;void add(const Form&g){f^=g.f;b^=g.b;}};
struct Lin{
 array<Form,27>P{};int rank=0;
 bool add(Form h){
  while(h.f){int i=63-__builtin_clzll(h.f);if(P[i].f)h.add(P[i]);else{P[i]=h;++rank;return true;}}
  return h.b==0;
 }
};
struct H{U a,b,q,tag;};
struct R{U a,q,o,i;};
vector<U> rels(const vector<R>&X){
 array<U,8>P{},Q{};vector<U>O;
 for(U i=0;i<X.size();i++){
  U v=pm(X[i].a,X[i].q,2),z=1u<<i;
  while(v){int j=31-__builtin_clz(v);if(P[j])v^=P[j],z^=Q[j];else{P[j]=v;Q[j]=z;break;}}
  if(!v)O.push_back(z);
 }
 return O;
}
const array<U,3>axis{pm(1,1,3),pm(2,2,3),pm(4,4,3)};
U liftH(U x){U p=0;for(int j=0;j<3;j++)if(x>>j&1)p^=axis[j];return p;}
vector<vector<U>> possible_kernels(int d){
 if(!d)return {{}};
 if(d==1){vector<vector<U>>V;for(U i=1;i<8;i++)V.push_back({liftH(i)});return V;}
 vector<vector<U>>V;
 for(U j=1;j<8;j++){
  vector<U>P;for(U i=1;i<8;i++)if(!__builtin_parity(i&j))P.push_back(liftH(i));
  assert(P.size()==3);P.pop_back();V.push_back(P);
 }
 return V;
}
bool constraints(Lin&J,const vector<R>&X,const vector<U>&kernel){
 E K;for(U k:kernel)assert(K.ins(k));
 for(U mask:rels(X)){
  array<Form,12>F{};
  for(U z=mask;z;z&=z-1){const auto&u=X[__builtin_ctz(z)];
   for(int a=0;a<4;a++)if(u.a>>a&1)for(int b=0;b<3;b++)
    F[3*a+b].add({1ull<<(3*u.i+b),u.o>>b&1});
  }
  for(int j=11;j>=0;j--)if(K.A[j]){
   for(int q=0;q<j;q++)if(K.A[j]>>q&1)F[q].add(F[j]);
   F[j]={};
  }
  for(auto f:F)if(!J.add(f))return false;
 }
 return true;
}
struct Solve{
 int ka,kb;vector<H>X;array<vector<H>,3>D;
 uint64_t selections=0,rough=0,tight=0;
 vector<H>out;
 Solve(const PSub&A,const PSub&B,int a,int b):ka(a),kb(b){
  for(int k=0;k<3;k++){
   Diags D0;assert(covers(A,B,D0,k));
   for(U q=1;q<=3;q++)for(U s=D0.d[k][q-1];s;s&=s-1){U a=__builtin_ctz(s);D[k].push_back({a,a^(1u<<k),q,U(k)});}
  }
 }
 bool finish(){
  ++selections;
  vector<R>A,B,AB;
  Lin L0;U seen=0;int fixed=0;
  for(U j=0;j<X.size();j++){
   const auto&u=X[j];A.push_back({u.a,u.q,0,j});B.push_back({u.b,u.q,1u<<u.tag,j});
   if(fixed<2&&!(seen>>u.q&1)){seen|=1u<<u.q;++fixed;for(int k=0;k<3;k++)assert(L0.add({1ull<<(3*j+k),0}));}
  }
  AB=A;AB.insert(AB.end(),B.begin(),B.end());if(!constraints(L0,AB,{axis[0],axis[1],axis[2]}))return false;++rough;
  for(auto K:possible_kernels(ka)){auto L=L0;if(!constraints(L,A,K))continue;
   for(auto T:possible_kernels(kb)){auto Q=L;if(!constraints(Q,B,T))continue;
    ++tight;if(out.empty())out=X;
   }
  }
  return !out.empty();
 }
 bool dfs(int k,int early,int left,E L){
  if(k==3)return finish();
  if(!left){E M;if(k<2)assert(M.ins(1u<<(k+1)));return dfs(k+1,0,3,M);}
  bool ok=false;
  for(int i=early;i+left<=int(D[k].size());i++){
   auto C=L;if(!C.ins(D[k][i].a))continue;
   X.push_back(D[k][i]);ok|=dfs(k,i+1,left-1,C);X.pop_back();
  }
  return ok;
 }
};
int main(int argc,char**argv){
 int da=stoi(argv[1]),db=stoi(argv[2]);unsigned hi=stoul(argv[3]);auto A=project_subspaces(da),B=db==da?A:project_subspaces(db);string s;
 int h=10-da-db;assert(0<=h&&h<=2);uint64_t n=0,subsets=0,rough=0,tight=0,cases=0;
 while(getline(cin,s))if(s.starts_with("PASS ")){
  int i,j;istringstream I(s.substr(5));I>>i>>j;assert(I);if(++n>hi)break;
  assert(A[i].intersect(B[j])==2-h);
  for(int a=0;a<=h;a++){
   int b=h-a;if(da+a<3||da+a>7||db+b<3||db+b>7)continue;
   Solve S(A[i],B[j],a,b);E M;M.ins(1);bool found=S.dfs(0,0,3,M);subsets+=S.selections;rough+=S.rough;tight+=S.tight;
   if(found){++cases;cout<<"LIFT "<<i<<' '<<j<<" kernels "<<a<<' '<<b<<" tight "<<S.tight;for(auto u:S.out)cout<<" ("<<u.a<<','<<u.b<<','<<u.q<<','<<u.tag<<')';cout<<'\n';}
  }
 }
 cout<<"SUMMARY "<<da<<' '<<db<<" cases "<<n<<" subsets "<<subsets<<" rough "<<rough<<" tight "<<tight<<" passed "<<cases<<endl;
}
