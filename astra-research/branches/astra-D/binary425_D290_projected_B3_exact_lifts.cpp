#define D282_LIBRARY
#include "binary425_D282_two_mixed_seed_completion_search.cpp"
using std::array;
using std::vector;
U m8(U a,U z){U r=0;for(int i=0;i<4;i++)if(a>>i&1)r|=z<<(2*i);return r;}
struct X8{
 array<U,8>A{};
 bool ins(U a){while(a){int i=31-__builtin_clz(a);if(A[i])a^=A[i];else{A[i]=a;return true;}}return false;}
};
struct Sub8 {
 array<uint64_t,4>T{};
 array<vector<U>,3>P;
 array<U,256>coord;
 vector<pair<U,U>>rays;
 Sub8(const array<U,4>&r){
  coord.fill(99);
  for(U i=0;i<16;i++){
   U v=0;for(int j=0;j<4;j++)if(i>>j&1)v^=r[j];
   assert(!(T[v/64]>>(v%64)&1));
   T[v/64]|=1ull<<(v%64);coord[v]=i;
  }
  for(U t=1;t<=3;t++)for(U u=1;u<16;u++){
   U v=m8(u,t);if(coord[v]!=99){P[t-1].push_back(u);rays.emplace_back(u,t);}
  }
 }
 bool comp(const Sub8&v)const{
  return (T[0]&v.T[0])==1&&!(T[1]&v.T[1])&&!(T[2]&v.T[2])&&!(T[3]&v.T[3]);
 }
};
struct QuotCase{
 int id;Physical N;vector<LPair>R;
 array<vector<U>,16>tag;
 array<array<vector<U>,16>,16>SE;
 uint64_t passed=0,search=0,lifts=0;
 QuotCase(int i,array<U,4>a,array<U,4>b):id(i){
  // Use native 5-column storage with columns 0..2 in the saturated strip.
  for(int j=0;j<4;j++)assert(N.insert(pm(a[j],b[j])));
  for(U u=1;u<16;u++)for(U v=1;v<8;v++){
   U z=0;
   if(N.coord(pm(u,v),z)){
    R.push_back({u,v,pm(u,v)});tag[u].push_back(v);
    for(U q=1;q<16;q++)if(q!=u)SE[u][q].push_back(pm(q,v));
   }
  }
 }
};
struct Lin32{
 array<U,32>P{},Y{};
 bool add(U a,U c){
  while(a){
   int i=31-__builtin_clz(a);
   if(P[i]){a^=P[i];c^=Y[i];}
   else{P[i]=a;Y[i]=c;return true;}
  }
  return !c;
 }
 array<U,32>sol()const{
  array<U,32>v{};
  for(int i=0;i<32;i++)if(P[i]){
   U h=Y[i];for(U u=(P[i]^(1u<<i));u;u&=u-1)h^=v[low(u)];v[i]=h;
  }
  return v;
 }
 static U pt(U w,int k,int side){return w<<(4*k+16*side);}
 bool pure(U w,U a,int side){
  int p=low(a);
  for(int j=0;j<4;j++)if(j!=p){
   if(!add(pt(w,j,side)^(a>>j&1?pt(w,p,side):0),0))return false;
  }
  return true;
 }
 static U value(const array<U,32>&v,U w,U a,int side){
  U z=0;int off=4*low(a)+16*side;for(U u=w;u;u&=u-1)z^=v[off+low(u)];return z;
 }
};
struct hoption{U a,b,u,v,t,z,c,d;};
vector<hoption>menu(const QuotCase&C,const Sub8&A,const Sub8&B){
 vector<hoption>S;
 for(U t=1;t<4;t++)for(U u:A.P[t-1])for(U v:B.P[t-1]){
  U a=u^v;assert(a&&a!=u&&a!=v);
  for(U b:C.tag[a])S.push_back({a,b,u,v,t,pm(u,b),A.coord[m8(u,t)],B.coord[m8(v,t)]});
 }
 return S;
}
struct L8{
 array<U,4>C{};
 int n=0;
 bool ins(U w){
  for(;w;){int j=31-__builtin_clz(w);
   if(C[j])w^=C[j];else{C[j]=w;n++;return true;}
  }
  return false;
 }
};
using LR=array<vector<pair<U,U>>,2>;
uint64_t nodes=0,filled=0;
bool fillbasis(const array<const Sub8*,2>&Sub,Lin32 L,array<L8,2>D,LR&R,int side,size_t start){
 if(side==2){++filled;return true;}
 if(D[side].n==4)return fillbasis(Sub,L,D,R,side+1,0);
 auto&T=*Sub[side];
 for(size_t j=start;j<T.rays.size();j++){
  auto [a,t]=T.rays[j];U w=T.coord[m8(a,t)];auto E=D;
  if(!E[side].ins(w))continue;
  auto N=L;if(!N.pure(w,a,side))continue;
  R[side].emplace_back(a,t);
  if(fillbasis(Sub,N,E,R,side,j+1)){L=N;return true;}
  R[side].pop_back();
 }
 return false;
}
// Variant returns the actual final 3 simultaneous linear solutions.
bool complete(const array<const Sub8*,2>&Sub,Lin32 L,array<L8,2>D,LR&R,int side,size_t start,Lin32&out){
 if(side==2){++filled;out=L;return true;}
 if(D[side].n==4)return complete(Sub,L,D,R,side+1,0,out);
 auto&T=*Sub[side];
 for(size_t j=start;j<T.rays.size();j++){
  auto [a,t]=T.rays[j];U w=T.coord[m8(a,t)];auto E=D;
  if(!E[side].ins(w))continue;
  auto N=L;if(!N.pure(w,a,side))continue;
  R[side].emplace_back(a,t);
  if(complete(Sub,N,E,R,side,j+1,out))return true;
  R[side].pop_back();
 }
 return false;
}
bool visit(QuotCase&C,const array<const Sub8*,2>&S,const vector<hoption>&H,index_sequence<>,size_t start,Physical P,Lin32 L,vector<hoption>&marks,Alg&O){
 ++nodes;
 if(marks.size()==8){
  array<L8,2>D;LR R;
  for(auto h:marks){
   if(D[0].ins(h.c))R[0].emplace_back(h.u,h.t);
   if(D[1].ins(h.d))R[1].emplace_back(h.v,h.t);
  }
  Lin32 T;
  if(!complete(S,L,D,R,0,0,T))return false;
  auto w=T.sol();array<vector<LPair>,3>B;
  B[0]=C.R;vector<ABslot>Q;
  for(int i=0;i<2;i++)for(auto [a,t]:R[i]){
   U c=S[i]->coord[m8(a,t)],b=Lin32::value(w,c,a,i)|(t<<3);
   B[1+i].push_back({a,b,pm(a,b)});
  }
  for(auto h:marks){
   U v=Lin32::value(w,h.c,h.u,0)|(h.t<<3);
   assert((Lin32::value(w,h.d,h.v,1)|(h.t<<3))==(v^h.b));
   Q.push_back(slot(LA(h.a,1)^LA(h.u,2),LB(v,1)^LB(h.b,2)));
  }
  return build32(B,Q,O);
 }
 auto Pmax=P;
 for(size_t j=start;j<H.size();j++)Pmax.insert(H[j].z);
 if(Pmax.B.size()<12)return false;
 for(size_t j=start;j<H.size();j++){
  auto h=H[j];auto E=P;if(!E.insert(h.z))continue;
  auto F=L;
  if(!F.pure(h.c,h.u,0)||!F.pure(h.d,h.v,1))continue;
  if(!F.add(Lin32::pt(h.c,low(h.u),0)^Lin32::pt(h.d,low(h.v),1),h.b))continue;
  marks.push_back(h);
  if(visit(C,S,H,index_sequence<>{},j+1,E,F,marks,O))return true;
  marks.pop_back();
 }
 return false;
}
int main(int argc,char**argv){
 vector<U>V;
 for(U a=1;a<16;a++)for(U b=1;b<4;b++)V.push_back(m8(a,b));
 set<array<U,8>> Cs;
 for(int i=0;i<45;i++)for(int j=i+1;j<45;j++)for(int k=j+1;k<45;k++)for(int l=k+1;l<45;l++){
  X8 M;M.ins(V[i]);if(!M.ins(V[j])||!M.ins(V[k])||!M.ins(V[l]))continue;
  array<U,8>Z{};
  for(int p=0;p<8;p++)if(M.A[p]){
   U r=M.A[p];for(int q=p-1;q>=0;q--)if(r>>q&1)r^=Z[q];Z[p]=r;
  }
  Cs.insert(Z);
 }
 vector<Sub8>S;for(auto C:Cs){array<U,4>r{};int k=0;for(U u:C)if(u)r[k++]=u;assert(k==4);S.emplace_back(r);}
 cout<<"projected rankone generated 4D spaces "<<S.size()<<endl;
 vector<QuotCase>A;int id,lo=atoi(argv[1]),hi=atoi(argv[2]),cid=atoi(argv[3]);array<U,4>a,b;
 while(cin>>id>>a[0]>>a[1]>>a[2]>>a[3]>>b[0]>>b[1]>>b[2]>>b[3])if(cid<0||id==cid)A.emplace_back(id,a,b);
 assert(A.size()==1||A.size()==16);
 uint64_t total=0;
 for(int i=lo;i<(int)S.size()&&i<hi;i++){
  for(int j=0;j<i;j++)if(S[i].comp(S[j])){
   total++;
   array<U,16>P{};
   for(int t=0;t<3;t++)for(U u:S[i].P[t])for(U v:S[j].P[t])P[u^v]|=1u<<u;
   if(!any_of(P.begin(),P.end(),[](U a){return a;}))continue;
   for(auto &c:A){
    auto X0=c.N;
    for(U sa=1;sa<16&&X0.B.size()<12;sa++)for(U x=P[sa];x&&X0.B.size()<12;x&=x-1)
     for(U y:c.SE[sa][low(x)])X0.insert(y);
    if(X0.B.size()<12)continue;
    ++c.passed;
    auto H=menu(c,S[i],S[j]);
    assert(H.size()>=8);
    Alg O;vector<hoption>marks;
    ++c.search;
    if(visit(c,{&S[i],&S[j]},H,index_sequence<>{},0,c.N,Lin32{},marks,O)){
     cout<<"SUCCESS case "<<c.id<<" spaces "<<i<<' '<<j<<" after "<<total<<" rank "<<O.size()<<endl;
     for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
    }
   }
  }
  if(i&&i%1000==0)cout<<"progress "<<i<<" pairs "<<total<<" dfs "<<nodes<<" leaves "<<filled<<endl;
 }
 cout<<"SUMMARY range "<<lo<<' '<<hi<<" pairs "<<total<<" dfs "<<nodes<<" leaves "<<filled<<endl;
 for(auto&c:A)cout<<"case "<<c.id<<" projected pass "<<c.passed<<" complete attempted "<<c.search<<endl;
}
