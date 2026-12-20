#define main d529_main
#include "binary425_D529_width3_trace_graph.cpp"
#undef main
#include <map>
#include <set>
#include <regex>
#include <string>
using W=uint64_t;
const U au[4]={1,2,4,7};
struct E20{array<U,20>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}U rem(U a)const{for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j];return a;}};
U dy(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(5*j);return z;}
U pi(U t){U z=0;for(int i=0;i<4;i++){z|=((t>>(5*i+3))&1)<<i;z|=((t>>(5*i+4))&1)<<(4+i);}return z;}
array<U,8> rref(array<U,8>R){for(int j=0;j<8;j++)if(R[j])for(int i=j+1;i<8;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
U lift(const array<U,8>&X,U y){U z=0;for(;y;y&=y-1)z^=X[__builtin_ctz(y)];return z;}
W key(U a,U b){return W(a)|(W(b)<<20);}

struct S1{uint64_t charts=0,low=0,basis=0,K=0,bad=0,geom=0,rank=0;

 uint64_t H=0,H8=0,branches=0,P=0,colourseed=0,completions=0;};
struct Atom { U x,y,d,q,f,ty; };
struct C2{
 array<U,2>p{},w{};
 E20 l;
 bool add(U f,U x,E20&R,const E20&L){
  while(f){int k=31-__builtin_clz(f);if(p[k]){f^=p[k];x^=w[k];}else{p[k]=f;w[k]=x;return true;}}
  assert(!L.rem(x));
  if(!l.rem(x))return true;if(!R.rem(x))return false;l.ins(x);R.ins(x);return true;
 }
};
struct Both{
 C2 a,b;E20 R;
 bool add(const Atom&z,const E20&L){return a.add(z.f,z.x,R,L)&&b.add(z.f,z.y,R,L);}
};
struct Exact{
 const E20&L,&LT;S1&S;
 array<vector<Atom>,4>H;
 vector<Atom>M;
 array<U,4>o{0,1,2,3};
 E20 T;
 Exact(const E20&L,const E20&LT,S1&S):L(L),LT(LT),S(S){
  for(U i=0;i<4;i++)T.ins(dy(au[i],v[i]));
 }
 void mixed(size_t lo,E B,Both C){
  ++S.branches;
  if(B.r==4){
   ++S.P;if(S.P<=8)cout<<"COLOR groups "<<S.charts<<' '<<S.low<<" min "<<C.a.l.r<<' '<<C.b.l.r<<" aggregate "<<C.R.r<<endl;
   return;
  }
  for(size_t j=lo;j<M.size();j++){
   const auto &x=M[j];E A=B;A.ins(x.ty);if(A.r==B.r)continue;
   Both D=C;if(!D.add(x,L))continue;
   mixed(j+1,A,D);
  }
 }
 void high(U i,const E20&D,Both C){
  ++S.H;if(i==4){++S.H8;mixed(0,E{},C);return;}
  auto &P=H[o[i]];
  for(size_t x=0;x<P.size();x++){
   Both M=C;if(!M.add(P[x],L))continue;E20 ZZ=D;ZZ.ins(P[x].d);if(ZZ.r==D.r)continue;
   for(size_t y=x+1;y<P.size();y++)if(P[x].q!=P[y].q){
    Both N=M;if(!N.add(P[y],L))continue;E20 Z=ZZ;Z.ins(P[y].d);if(Z.r==ZZ.r)continue;
    high(i+1,Z,N);
   }
  }
 }
 void run(){
  sort(o.begin(),o.end(),[&](U a,U b){return H[a].size()<H[b].size();});
  Both C;C.R=T;high(0,LT,C);
 }
};
void test(const AT&H,const array<Vec,4>&V,const E20&L,const E20&LT,const vector<array<U,2>>&C,S1&S){
  ++S.low;
  array<U,4>T{0,0,0,0};
  for(auto [a,b]:C){U z=L.rem(dy(a,b));if(!z)continue;if(!T[1])T[1]=z;else if(!T[2]&&z!=T[1])T[2]=z;}
  assert(T[1]&&T[2]);T[3]=T[1]^T[2];
  auto tp=[&](U x){for(int s=0;s<4;s++)if(T[s]==x)return s;assert(false);return -1;};
  map<W,U>M;map<W,vector<Atom>>MM;array<set<W>,4>D; 
  for(auto [a,b]:C){const U t=L.rem(dy(a,b));if(!t)continue;const int s=tp(t);
    for(U c=1;c<32;c++)if(c!=b){U X=dy(a,c),Y=dy(a,b^c),x=L.rem(X),y=x^t;W k=key(x,y);M[k]|=1;D[s].insert(k);MM[k].push_back({X,Y,0,0,U(s),U(s|(s<<2))});}
    for(U c=1;c<16;c++)if(c!=a){U X=dy(c,b),Y=dy(a^c,b),x=L.rem(X),y=x^t;W k=key(x,y);M[k]|=2;D[s].insert(k);MM[k].push_back({X,Y,0,0,U(s),U(s)});}
  }
  map<W,vector<array<U,6>>>HM;
  for(U i=0;i<4;i++)for(U q=1;q<=3;q++)for(U e:{0u,1u})for(U f:{0u,1u}){
    U a=H[q][i]^(e?au[i]:0), b=(q<<3)^V[q][i]^(f?v[i]:0);
    U X=dy(a,b),Y=dy(a^au[i],b^v[i]),x=L.rem(X),y=L.rem(Y);
    if(x==y&&x)continue;
    HM[key(x,y)].push_back({i,q,dy(a,v[i]),X,Y,U(tp(x^y))});
  }
  set<array<W,4>>seen;
  for(int s=1;s<=3;s++)for(int t=s+1;t<=3;t++)for(W p:D[s])for(W q:D[t]){
    ++S.basis;array<W,4>K{};K[s]=p;K[t]=q;K[s^t]=p^q;if(!seen.insert(K).second)continue;++S.K;
    E B;
    for(U j=1;j<=3;j++){
      auto it=M.find(K[j]);if(it==M.end())continue;
      if(it->second&1)B.ins(j|(j<<2));
      if(it->second&2)B.ins(j);
    }
    if(B.r<4)continue;++S.bad;
    array<U,4>J{};vector<array<U,6>>G;
    for(W k:K){auto it=HM.find(k);if(it==HM.end())continue;
      for(auto x:it->second){J[x[0]]|=1u<<x[1];G.push_back(x);}
    }
    bool ok=true;for(U j:J)if(__builtin_popcount(j)<2)ok=false;
    if(!ok)continue;++S.geom;
    E20 Y=LT;for(const auto&g:G)Y.ins(g[2]);
    if(Y.r<20)continue;++S.rank;
    Exact A(L,LT,S);for(auto g:G)A.H[g[0]].push_back({g[3],g[4],g[2],g[1],g[5],0});
    for(U j=1;j<=3;j++){auto I=MM.find(K[j]);if(I!=MM.end())A.M.insert(A.M.end(),I->second.begin(),I->second.end());}
    A.run();
  }
}
void chart(const AT&H,const array<Vec,4>&V,const array<U,2>&Tail,S1&S){
  ++S.charts;E20 LT;array<U,8>X{};vector<array<U,2>>C;
  for(U i=0;i<4;i++)LT.ins(dy(au[i],v[i]));
  for(U i=0;i<3;i++)for(U s=0;s<2;s++){
    U q=1u<<s;U u=dy(au[i],(q<<3)^V[q][i])^dy(H[q][i],v[i]);assert(pi(u)==1u<<(i+4*s));X[i+4*s]=u;LT.ins(u);
  }
  for(U s=0;s<2;s++){U u=dy(8,1u<<(s+3))^Tail[s];assert(pi(u)==1u<<(3+4*s));X[3+4*s]=u;LT.ins(u);}
  assert(LT.r==12);E P;set<U>D;
  for(U a=1;a<16;a++)for(U b=1;b<32;b++)if(!LT.rem(dy(a,b))){
    C.push_back({a,b});U t=pi(dy(a,b));if(t){D.insert(t);P.ins(t);}
  }assert(P.r==8);
  set<array<U,8>>current,next;current.insert(array<U,8>{});
  for(int k=0;k<6;k++){
    next.clear();
    for(auto R:current)for(U p:D){E U0;U0.P=R;U0.r=k;U0.ins(p);if(U0.r==k+1)next.insert(rref(U0.P));}
    current.swap(next);
  }
  cout<<"GRAPH "<<S.charts<<" rankone "<<C.size()<<" radical "<<D.size()<<" old "<<current.size()<<endl;
  for(const auto&R:current){E20 L;for(U i=0;i<4;i++)L.ins(dy(au[i],v[i]));for(U p:R)if(p)L.ins(lift(X,p));
    assert(L.r==10);test(H,V,L,LT,C,S);}
}
int main(){
 setup();S1 S;string line;regex get("[0-9]+");
 while(getline(cin,line))if(line.starts_with("CIRCUIT alpha ")){
  vector<U>Z;for(sregex_iterator i(line.begin(),line.end(),get),j;i!=j;i++)Z.push_back(stoul(i->str()));
  assert(Z.size()==15);AT H{};array<Vec,4>V{};
  for(U i=0;i<4;i++){H[1][i]=Z[2*i];H[2][i]=Z[2*i+1];H[3][i]=H[1][i]^H[2][i];}
  V[1]=B[Z[8]];V[2]=B[Z[9]];V[3]=B[Z[8]^Z[9]];
  chart(H,V,{Z[10],Z[11]},S);
 }
 cout<<"SUMMARY charts "<<S.charts<<" low "<<S.low<<" bases "<<S.basis<<" K "<<S.K<<" bad "<<S.bad<<" geom "<<S.geom<<" rank8 "<<S.rank<<" highnodes "<<S.H<<" fullhigh "<<S.H8<<" mixednodes "<<S.branches<<" globalcolor "<<S.P<<endl;
}
