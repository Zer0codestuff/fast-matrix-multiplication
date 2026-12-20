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


struct St534{uint64_t read=0,charts=0,catcut=0,low=0,wrong=0,bad=0,geom=0,full=0,old=0,orth=0,raw=0,shape=0,hn=0,h8=0,ok=0;};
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
 vector<Atom>H;
 array<vector<Atom>,2>M;
 Lift(const E20&LT,const E20&L,St534&S):LT(LT),L(L),S(S){}
 void high(size_t i,const E20&D,Three C){
  ++S.hn;
  if(D.r==20){
   ++S.h8;
   for(auto a:M[0]){Three R=C;if(!R.add(a,L))continue;
    for(auto b:M[1]){Three N=R;if(!N.add(b,L))continue;
     ++S.ok;if(S.ok<=25)cout<<"FIBER "<<S.charts<<' '<<S.low<<" old "<<S.old<<" rank "<<N.R.r<<endl;
    }
   }
   return;
  }
  if(H.size()-i < (size_t)(20-D.r))return;
  E20 possible=D;for(size_t j=i;j<H.size();j++)possible.ins(H[j].d);if(possible.r<20)return;
  for(size_t j=i;j<H.size();j++){
   E20 R=D;R.ins(H[j].d);if(R.r==D.r)continue;
   Three V=C;if(!V.add(H[j],L))continue;
   high(j+1,R,V);
  }
 }
 void run(const Atom&g){Three C;assert(C.add(g,L));high(0,LT,C);}
};
void replay(const E20&LG,const E20&LT,const vector<array<U,2>>&C,const vector<Atom>&H,const vector<Atom>&M,St534&S){
 vector<U>P;for(U u:LG.P)if(u)P.push_back(u);assert(P.size()==11);
 vector<U>G;for(auto [a,b]:C)if(!LG.rem(dy(a,b)))G.push_back(dy(a,b));
 vector<U>mask(G.size());array<U,20>E{},Q{};
 for(U j=0;j<11;j++){U a=P[j],b=1u<<j;while(a){U k=31-__builtin_clz(a);if(E[k])a^=E[k],b^=Q[k];else{E[k]=a;Q[k]=b;break;}}assert(a);}
 for(size_t j=0;j<G.size();j++){
  U a=G[j],b=0;while(a){U k=31-__builtin_clz(a);assert(E[k]);a^=E[k];b^=Q[k];}mask[j]=b;
 }
 for(U f=1;f<(1u<<11);f++){
  E20 L;for(size_t j=0;j<G.size();j++)if(!__builtin_parity(f&mask[j]))L.ins(G[j]);
  if(L.r!=10)continue;++S.old;
  map<W,array<vector<Atom>,2>>MP;
  for(Atom a:M)MP[tri(L.rem(a.x),0,L.rem(a.y))][a.ty].push_back(a);
  for(size_t g=0;g<G.size();g++)if(__builtin_parity(f&mask[g])){
   U u=G[g],rr=L.rem(u);assert(rr);
   for(U j=0;j<3;j++){
    ++S.orth;
    Atom O{j==0?0u:u,j==1?0u:u,j==2?0u:u,0,0,1,0};
    W p=tri(L.rem(O.x),L.rem(O.c),L.rem(O.y));
    set<W>Kseen;
    for(const auto &[z,A]:MP){
     W q=min(z,z^p);if(!Kseen.insert(q).second)continue;++S.raw;
     Lift F(LT,L,S);
     for(U h=2;h<=3;h++){
      auto It=MP.find(h==2?q:q^p);if(It==MP.end())continue;
      for(U k=0;k<2;k++)for(Atom a:It->second[k]){a.f=h;F.M[k].push_back(a);}
     }
     if(F.M[0].empty()||F.M[1].empty())continue;
     E20 Y=LT;
     for(Atom a:H){W w=tri(L.rem(a.x),L.rem(a.c),L.rem(a.y));
      U h=w==0?0:w==p?1:w==q?2:w==(q^p)?3:4;if(h==4)continue;
      a.f=h;F.H.push_back(a);Y.ins(a.d);
     }
     if(Y.r<20)continue;++S.shape;F.run(O);
    }
   }
  }
 }
}

void test(const E20&L,const E20&LT,const vector<array<U,2>>&C,const vector<Atom>&H,St534&S){
  ++S.low;U t=0;for(auto [a,b]:C)if((t=L.rem(dy(a,b))))break;assert(t);
  size_t outside=0;for(auto [a,b]:C)outside+=L.rem(dy(a,b))!=0;if(outside<2)return;
  map<W,U>M;map<W,vector<Atom>>MM;
  for(auto [a,b]:C){const U u=L.rem(dy(a,b));if(!u)continue;assert(u==t);
    for(U c=1;c<32;c++)if(c!=b){U X=dy(a,c),Y=dy(a,b^c),x=L.rem(X),y=x^t;W k=key(x,y);M[k]|=1;MM[k].push_back({X,0,Y,0,0,0,0});}
    for(U c=1;c<16;c++)if(c!=a){U X=dy(c,b),Y=dy(a^c,b),x=L.rem(X),y=x^t;W k=key(x,y);M[k]|=2;MM[k].push_back({X,0,Y,0,0,0,1});}
  }
  map<W,vector<Atom>>HM;E20 J=LT;
  for(Atom a:H){
    if(L.rem(a.c))continue;U x=L.rem(a.x),y=L.rem(a.y);if(x==y&&x)continue;
    HM[key(x,y)].push_back(a);J.ins(a.d);
  }
  if(J.r<20)return;
  for(const auto &[k,f]:M){++S.wrong;if(f!=3)continue;++S.bad;
    E20 Y=LT;vector<Atom>GH;
    for(W d:array<W,2>{0,k}){auto it=HM.find(d);if(it==HM.end())continue;
      for(auto x:it->second){Y.ins(x.d);GH.push_back(x);}
    }
    if(Y.r<20)continue;++S.full;replay(L,LT,C,GH,MM[k],S);
  }
}
array<U,20> rref20(array<U,20>R){for(int j=0;j<20;j++)if(R[j])for(int i=j+1;i<20;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
void sub(size_t i,const vector<U>&Z,E20 L,set<array<U,20>>&S){
 if(L.r==11){S.insert(rref20(L.P));return;}
 if(Z.size()-i < (size_t)(11-L.r))return;
 for(size_t j=i;j<Z.size();j++)if(L.rem(Z[j])){E20 R=L;R.ins(Z[j]);sub(j+1,Z,R,S);}
}
void chart(const E20&LT,const vector<array<U,2>>&C,St534&S){
  ++S.charts;if(C.size()<13){++S.catcut;return;}vector<U>Z;vector<Atom>H;
  for(auto [u,v0]:C){
   U clean=dy(u,v0);Z.push_back(clean);
   for(U a=1;a<16;a++)if(a!=u)for(U b=1;b<32;b++)if(b!=v0){
    U d=dy(a,v0);if(LT.rem(d^dy(u,b))||!LT.rem(d))continue;
    H.push_back({dy(a,b),clean,dy(a^u,b^v0),d,0,0,0});
   }
  }
  set<array<U,20>>W;sub(0,Z,E20{},W);
  for(auto P:W){E20 L;L.P=P;L.r=11;test(L,LT,C,H,S);}
  if(S.charts%16==0)cout<<"progress read "<<S.read<<" unique "<<S.charts<<" halves "<<S.low<<" rank8 "<<S.full<<" old "<<S.old<<" ortho "<<S.orth<<" raw "<<S.raw<<" with8 "<<S.shape<<" nodes "<<S.hn<<" h8 "<<S.h8<<" survive "<<S.ok<<endl;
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
 cout<<"SUMMARY read "<<S.read<<" charts "<<S.charts<<" catcut "<<S.catcut<<" low "<<S.low<<" K "<<S.wrong<<" bad "<<S.bad<<" rank8 "<<S.full<<" old "<<S.old<<" ortho "<<S.orth<<" raw "<<S.raw<<" shape "<<S.shape<<" highnodes "<<S.hn<<" high8 "<<S.h8<<" surviving "<<S.ok<<endl;
}
