#define main d529_main
#include "binary425_D529_width3_trace_graph.cpp"
#undef main
#include <map>
#include <set>
#include <regex>
#include <string>
using W=uint64_t;

struct E20{array<U,20>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}U rem(U a)const{for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j];return a;}};
U dy(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(5*j);return z;}
U pi(U t){U z=0;for(int i=0;i<4;i++){z|=((t>>(5*i+3))&1)<<i;z|=((t>>(5*i+4))&1)<<(4+i);}return z;}
array<U,8> rref(array<U,8>R){for(int j=0;j<8;j++)if(R[j])for(int i=j+1;i<8;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
U lift(const array<U,8>&X,U y){U z=0;for(;y;y&=y-1)z^=X[__builtin_ctz(y)];return z;}
W key(U a,U b){return W(a)|(W(b)<<20);}


struct St534{uint64_t read=0,charts=0,catcut=0,low=0,wrong=0,bad=0,geom=0,hn=0,h8=0,mn=0,ok=0;};
struct Atom { U x,c,y,d,q,f,ty; };
struct C2{
 array<U,2>p{},w{};
 E20 l;
 bool add(U f,U x,E20&R,const E20&L){
  while(f){int k=31-__builtin_clz(f);if(p[k]){f^=p[k];x^=w[k];}else{p[k]=f;w[k]=x;return true;}}
  assert(!L.rem(x));
  if(!l.rem(x))return true;if(!R.rem(x))return false;l.ins(x);R.ins(x);return true;
 }
};
struct Three{
 array<C2,3>C;E20 R;
 bool add(const Atom&z,const E20&L){return C[0].add(z.f,z.x,R,L)&&C[1].add(z.f,z.c,R,L)&&C[2].add(z.f,z.y,R,L);}
};
W tri(U a,U b,U c){return W(a)|(W(b)<<20)|(W(c)<<40);}

struct Lift{
 const E20&LT,&L;St534&S;
 vector<Atom>H,M;
 Lift(const E20&LT,const E20&L,St534&S):LT(LT),L(L),S(S){}
 void mixed(size_t lo,E B,Three C){
  ++S.mn;
  if(B.r==4){++S.ok;if(S.ok<=25)cout<<"FIBER "<<S.charts<<' '<<S.low<<" rank "<<C.R.r<<endl;return;}
  for(size_t j=lo;j<M.size();j++){
   const auto &x=M[j];E A=B;A.ins(x.ty);if(A.r==B.r)continue;
   Three D=C;if(!D.add(x,L))continue;
   mixed(j+1,A,D);
  }
 }
 void high(size_t i,const E20&D,Three C){
  ++S.hn;
  if(D.r==20){++S.h8;mixed(0,E{},C);return;}
  if(H.size()-i < (size_t)(20-D.r))return;
  E20 possible=D;for(size_t j=i;j<H.size();j++)possible.ins(H[j].d);if(possible.r<20)return;
  for(size_t j=i;j<H.size();j++){
   E20 R=D;R.ins(H[j].d);if(R.r==D.r)continue;
   Three V=C;if(!V.add(H[j],L))continue;
   high(j+1,R,V);
  }
 }
};
void test(const E20&L,const E20&LT,const vector<array<U,2>>&C,const vector<Atom>&H,St534&S){
  ++S.low;array<U,4>T{};
  for(auto [a,b]:C){U z=L.rem(dy(a,b));if(!z)continue;if(!T[1])T[1]=z;else if(!T[2]&&z!=T[1])T[2]=z;}
  assert(T[1]&&T[2]);T[3]=T[1]^T[2];
  auto tp=[&](U x){for(int s=0;s<4;s++)if(T[s]==x)return s;assert(false);return -1;};
  array<U,4>N0{};for(auto [a,b]:C)++N0[tp(L.rem(dy(a,b)))];
  U doubles=0,used=0;for(U f=1;f<=3;f++){if(N0[f])++used;if(N0[f]>=2)++doubles;}
  if(!(doubles>=2||(used==3&&doubles>=1)))return;
  map<W,U>M;map<W,vector<Atom>>MM;array<set<W>,4>D; 
  for(auto [a,b]:C){const U t=L.rem(dy(a,b));if(!t)continue;const int s=tp(t);
    for(U c=1;c<32;c++)if(c!=b){U X=dy(a,c),Y=dy(a,b^c),x=L.rem(X),y=x^t;W k=key(x,y);M[k]|=1;D[s].insert(k);MM[k].push_back({X,0,Y,0,0,U(s),U(s|(s<<2))});}
    for(U c=1;c<16;c++)if(c!=a){U X=dy(c,b),Y=dy(a^c,b),x=L.rem(X),y=x^t;W k=key(x,y);M[k]|=2;D[s].insert(k);MM[k].push_back({X,0,Y,0,0,U(s),U(s)});}
  }
  map<W,vector<Atom>>HM;E20 J=LT;
  for(Atom a:H){
    if(L.rem(a.c))continue;U x=L.rem(a.x),y=L.rem(a.y);
    if(x==y&&x)continue;
    a.f=tp(x^y);if(a.f && !M.contains(key(x,y))){ // may occur by summing two flags; keep it.
    }
    HM[key(x,y)].push_back(a);J.ins(a.d);
  }
  if(J.r<20)return;
  set<array<W,4>>seen;
  for(int s=1;s<=3;s++)for(int t=s+1;t<=3;t++)for(W p:D[s])for(W q:D[t]){
    array<W,4>K{};K[s]=p;K[t]=q;K[s^t]=p^q;if(!seen.insert(K).second)continue;++S.wrong;
    E B;
    for(U j=1;j<=3;j++){
      auto it=M.find(K[j]);if(it==M.end())continue;
      if(it->second&1)B.ins(j|(j<<2));
      if(it->second&2)B.ins(j);
    }
    if(B.r<4)continue;++S.bad;
    E20 Y=LT;vector<Atom>G;
    for(W k:K){auto it=HM.find(k);if(it==HM.end())continue;
      for(auto x:it->second){Y.ins(x.d);G.push_back(x);}
    }
    if(Y.r<20)continue;++S.geom;
    Lift Z(LT,L,S);Z.H.swap(G);
    for(U j=1;j<=3;j++){auto I=MM.find(K[j]);if(I!=MM.end())Z.M.insert(Z.M.end(),I->second.begin(),I->second.end());}
    Z.high(0,LT,Three{});
  }
}
array<U,20> rref20(array<U,20>R){for(int j=0;j<20;j++)if(R[j])for(int i=j+1;i<20;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
void sub(size_t i,const vector<U>&Z,E20 L,set<array<U,20>>&S){
 if(L.r==10){S.insert(rref20(L.P));return;}
 if(Z.size()-i < (size_t)(10-L.r))return;
 for(size_t j=i;j<Z.size();j++)if(L.rem(Z[j])){E20 R=L;R.ins(Z[j]);sub(j+1,Z,R,S);}
}
void chart(const E20&LT,const vector<array<U,2>>&C,St534&S){
  ++S.charts;if(C.size()<14){++S.catcut;return;}vector<U>Z;vector<Atom>H;
  for(auto [u,v0]:C){
   U clean=dy(u,v0);Z.push_back(clean);
   for(U a=1;a<16;a++)if(a!=u)for(U b=1;b<32;b++)if(b!=v0){
    U d=dy(a,v0);if(LT.rem(d^dy(u,b))||!LT.rem(d))continue;
    H.push_back({dy(a,b),clean,dy(a^u,b^v0),d,0,0,0});
   }
  }
  set<array<U,20>>W;sub(0,Z,E20{},W);
  for(auto P:W){E20 L;L.P=P;L.r=10;test(L,LT,C,H,S);}
  if(S.charts%16==0)cout<<"progress read "<<S.read<<" unique "<<S.charts<<" catcut "<<S.catcut<<" old "<<S.low<<" flags "<<S.wrong<<" bad "<<S.bad<<" geom "<<S.geom<<" hnodes "<<S.hn<<" h8 "<<S.h8<<" mixednodes "<<S.mn<<" survive "<<S.ok<<endl;
}
int main(){
 St534 S;string line;regex get("([0-9]+),([0-9]+)");set<array<U,20>>seen;
 while(getline(cin,line)){
  if(!line.starts_with("SOFT8 "))continue;++S.read;
  auto X=line.substr(line.find(" ATOMS")+6);vector<array<U,2>>C;E20 L;
  for(sregex_iterator i(X.begin(),X.end(),get),j;i!=j;i++){
   U a=stoul((*i)[1]),b=stoul((*i)[2]);C.push_back({a,b});L.ins(dy(a,b));
  }
  assert(L.r==12);if(!seen.insert(rref20(L.P)).second)continue;
  chart(L,C,S);
 }
 cout<<"SUMMARY read "<<S.read<<" unique "<<S.charts<<" catcut "<<S.catcut<<" old "<<S.low<<" flags "<<S.wrong<<" bad "<<S.bad<<" geom "<<S.geom<<" hnodes "<<S.hn<<" h8 "<<S.h8<<" mixednodes "<<S.mn<<" survive "<<S.ok<<endl;
}
