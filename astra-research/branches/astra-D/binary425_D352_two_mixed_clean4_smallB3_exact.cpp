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

bool build333(const array<vector<LPair>,3>&Q,const vector<ABslot>&H,LPair g,U us,U d,U anchor,Alg&O){
 vector<array<U,2>>AB;
 U P[3]{3,5,1};
 auto push=[&](U a,U b,U W){for(U p=1;p<4;p++)for(U q=1;q<4;q++){
    U z=(p&1?q:0)^((p&2?q:0)<<2);if(z==W)AB.push_back({LA(a,p),LB(b,q)});
 }};
 for(int h=0;h<3;h++){
   Physical L;
   for(auto [a,b,x]:Q[h])if(L.insert(x))for(U W:{P[h],P[h]^9u})push(a,b,W);
 }
 AB.push_back({LA(g.a,1),LB(anchor,1)^LB(g.b,2)});
 AB.push_back({LA(g.a,1)^LA(us,2),LB(d,2)});
 for(auto [a,b,x,z]:H)AB.push_back({a,b});
 assert(AB.size()==32);
 E EV;for(int k=0;k<32;k++)EV.add(dy(AB[k][0],AB[k][1],10),1ull<<k);
 assert(EV.Q.size()==32);
 O.resize(32);for(int k=0;k<32;k++){O[k][0]=AB[k][0];O[k][1]=AB[k][1];}
 for(int a=0;a<4;a++)for(int b=0;b<5;b++){
   V Z;for(int k=0;k<2;k++)Z.set((2*a+k)*10+5*k+b);
   B x=0;assert(EV.solve(Z,x));
   for(B u=x;u;u&=u-1)O[low(u)][2]|=1u<<(4*b+a);
 }
 assert(replay(O));return true;
}
struct GhostOpt{LPair x;U eta;Physical L;vector<LPair>B;vector<LPair>O;};
struct Special{U u,d,t,w;};
struct QuotCase{
 int id;Physical N;vector<LPair>R;vector<GhostOpt>G;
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
  for(auto x:R){
   U v=0;assert(N.coord(x.x,v));
   for(U eta=1;eta<16;eta++)if(__builtin_parity(v&eta)){
    Physical T;vector<LPair>B,O;
    for(auto y:R){
     U w=0;assert(N.coord(y.x,w));
     if(__builtin_parity(w&eta))O.push_back(y);else if(T.insert(y.x))B.push_back(y);
    }
    if(T.B.size()==3&&O.size()==2&&O[0].a==O[1].a)G.push_back({x,eta,T,B,O});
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
 bool pure(U w,U a,int side,U ga=0,U gb=0){
  int p=low(a);
  for(int j=0;j<4;j++)if(j!=p){
   U h=((ga>>j&1)^((a>>j&1)&(ga>>p&1)))?gb:0;
   if(!add(pt(w,j,side)^(a>>j&1?pt(w,p,side):0),h))return false;
  }
  return true;
 }
 static U value(const array<U,32>&v,U w,U a,int side){
  U z=0;int off=4*low(a)+16*side;for(U u=w;u;u&=u-1)z^=v[off+low(u)];return z;
 }
};
struct hoption{U a,b,u,v,t,z,c,d,flag;};
vector<hoption>menu(const QuotCase&C,const GhostOpt&G,const Sub8&A,const Sub8&B){
 vector<hoption>S;
 for(U t=1;t<4;t++)for(U u:A.P[t-1])for(U v:B.P[t-1]){
  U a=u^v;assert(a&&a!=u&&a!=v);
  for(U b:C.tag[a]){U s=0;assert(C.N.coord(pm(a,b),s));S.push_back({a,b,u,v,t,pm(u,b),A.coord[m8(u,t)],B.coord[m8(v,t)],U(__builtin_parity(s&G.eta))});}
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
bool visit(QuotCase&C,const GhostOpt&G,const Special&J,const array<const Sub8*,2>&S,const vector<hoption>&H,index_sequence<>,size_t start,Physical P,Lin32 L,vector<hoption>&marks,Alg&O){
 ++nodes;
 if(marks.size()==8){
  array<L8,2>D;LR R;
  for(auto h:marks){
   if(D[0].ins(h.c))R[0].emplace_back(h.u,h.t);
   if(!h.flag&&D[1].ins(h.d))R[1].emplace_back(h.v,h.t);
  }
  Lin32 T;
  if(!complete(S,L,D,R,0,0,T))return false;
  auto w=T.sol();array<vector<LPair>,3>B;
  B[0]=G.B;vector<ABslot>Q;
  for(int i=0;i<2;i++)for(auto [a,t]:R[i]){
   U c=S[i]->coord[m8(a,t)],b=Lin32::value(w,c,a,i)|(t<<3);
   B[1+i].push_back({a,b,pm(a,b)});
  }
  for(auto h:marks){
   U v=Lin32::value(w,h.c,h.u,0)|(h.t<<3);
   U corr=(h.flag&&((G.x.a^J.u)>>low(h.v)&1))?J.d:0;
   assert(((Lin32::value(w,h.d,h.v,1)^corr)|(h.t<<3))==(v^h.b));
   Q.push_back(slot(LA(h.a,1)^LA(h.u,2),LB(v,1)^LB(h.b,2)));
  }
  U anch=Lin32::value(w,J.w,G.x.a,1)^(((G.x.a^J.u)>>low(G.x.a)&1)?J.d:0)^G.x.b;
  return build333(B,Q,G.x,J.u,J.d,anch|(J.t<<3),O);
 }
 auto Pmax=P;
 for(size_t j=start;j<H.size();j++)Pmax.insert(H[j].z);
 if(Pmax.B.size()<12)return false;
 for(size_t j=start;j<H.size();j++){
  auto h=H[j];auto E=P;if(!E.insert(h.z))continue;
  auto F=L;
  if(!F.pure(h.c,h.u,0)||!F.pure(h.d,h.v,1,h.flag?(G.x.a^J.u):0,J.d))continue;
  if(!F.add(Lin32::pt(h.c,low(h.u),0)^Lin32::pt(h.d,low(h.v),1),h.b^((h.flag&&((G.x.a^J.u)>>low(h.v)&1))?J.d:0)))continue;
  marks.push_back(h);
  if(visit(C,G,J,S,H,index_sequence<>{},j+1,E,F,marks,O))return true;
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
 while(cin>>id>>a[0]>>a[1]>>a[2]>>a[3]>>b[0]>>b[1]>>b[2]>>b[3])if(((cid<0&&(id==8||id==9))||id==cid))A.emplace_back(id,a,b);
 assert(A.size()==1||A.size()==2);
 uint64_t total=0;
 for(int i=lo;i<(int)S.size()&&i<hi;i++){
  for(int j=0;j<i;j++)if(S[i].comp(S[j])){
   total++;
   array<U,16>P{};
   for(int t=0;t<3;t++)for(U u:S[i].P[t])for(U v:S[j].P[t])P[u^v]|=1u<<u;
   if(!any_of(P.begin(),P.end(),[](U a){return a;}))continue;
   for(auto &c:A){
    auto X0=c.N;
    for(U sa=1;sa<16&&X0.B.size()<11;sa++)for(U x=P[sa];x&&X0.B.size()<11;x&=x-1)
     for(U y:c.SE[sa][low(x)])X0.insert(y);
    if(X0.B.size()<11)continue;
    ++c.passed;
    for(int sw=0;sw<2;sw++)for(const auto &G:c.G){
      const Sub8 *SA=&S[sw?j:i],*V=&S[sw?i:j];
      auto H=menu(c,G,*SA,*V);
      if(H.size()<8)continue;
      auto R=G.L;
      for(auto h:H)R.insert(h.z);
      if(R.B.size()<11)continue;
      for(auto b:G.O)for(U u=1;u<16;u++)if(u!=G.x.a){
       auto Rplus=R;if(!Rplus.insert(pm(u,b.b)))continue;
       auto L=G.L;assert(L.insert(pm(u,b.b)));
       for(U t=1;t<4;t++){
        U z0=V->coord[m8(G.x.a,t)];if(z0==99)continue;
        Special J{u,b.b,t,z0};Lin32 L0;
        assert(L0.pure(z0,G.x.a,1,G.x.a^u,b.b));
        Alg O;vector<hoption>marks;
        ++c.search;
        if(visit(c,G,J,{SA,V},H,index_sequence<>{},0,L,L0,marks,O)){
         cout<<"SUCCESS case "<<c.id<<" spaces "<<i<<' '<<j<<" after "<<total<<" rank "<<O.size()<<endl;
         for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
        }
       }
      }
    }
   }
  }
  if(i&&i%1000==0)cout<<"progress "<<i<<" pairs "<<total<<" dfs "<<nodes<<" leaves "<<filled<<endl;
 }
 cout<<"SUMMARY range "<<lo<<' '<<hi<<" pairs "<<total<<" dfs "<<nodes<<" leaves "<<filled<<endl;
 for(auto&c:A)cout<<"case "<<c.id<<" projected pass "<<c.passed<<" complete attempted "<<c.search<<endl;
}
