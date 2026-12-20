#define main d529_main
#include "binary425_D529_width3_trace_graph.cpp"
#undef main
#include <map>
#include <set>
#include <regex>
#include <string>
using W=uint64_t;
U au[4]={1,2,4,7};
struct E20{array<U,20>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}U rem(U a)const{for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j];return a;}};
U dy(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(5*j);return z;}
U pi(U t){U z=0;for(int i=0;i<4;i++){z|=((t>>(5*i+3))&1)<<i;z|=((t>>(5*i+4))&1)<<(4+i);}return z;}
array<U,8> rref(array<U,8>R){for(int j=0;j<8;j++)if(R[j])for(int i=j+1;i<8;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
U lift(const array<U,8>&X,U y){U z=0;for(;y;y&=y-1)z^=X[__builtin_ctz(y)];return z;}
W key(U a,U b){return W(a)|(W(b)<<20);}


struct St534{uint64_t charts=0,low=0,wrong=0,bad=0,geom=0,full=0,old=0,orth=0,raw=0,shape=0,hn=0,h8=0,ok=0;};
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
 array<vector<Atom>,4>H;
 array<vector<Atom>,2>M;
 array<U,4>o{0,1,2,3};
 Lift(const E20&LT,const E20&L,St534&S):LT(LT),L(L),S(S){}
 void high(U i,const E20&D,Three C){
  ++S.hn;
  if(i==4){
   ++S.h8;
   for(auto a:M[0]){Three R=C;if(!R.add(a,L))continue;
    for(auto b:M[1]){Three N=R;if(!N.add(b,L))continue;
     ++S.ok;if(S.ok<=25)cout<<"FIBER "<<S.charts<<' '<<S.low<<" old "<<S.old<<" rank "<<N.R.r<<endl;
    }
   }
   return;
  }
  auto &P=H[o[i]];
  for(size_t x=0;x<P.size();x++){
   Three M=C;if(!M.add(P[x],L))continue;E20 ZZ=D;ZZ.ins(P[x].d);if(ZZ.r==D.r)continue;
   for(size_t y=x+1;y<P.size();y++)if(P[x].q!=P[y].q){
    Three N=M;if(!N.add(P[y],L))continue;E20 Z=ZZ;Z.ins(P[y].d);if(Z.r==ZZ.r)continue;
    high(i+1,Z,N);
   }
  }
 }
 void run(const Atom&g){
  sort(o.begin(),o.end(),[&](U a,U b){return H[a].size()<H[b].size();});
  Three C;assert(C.add(g,L));high(0,LT,C);
 }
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
     array<U,4>B{};
     for(Atom a:H){W w=tri(L.rem(a.x),L.rem(a.c),L.rem(a.y));
      U h=w==0?0:w==p?1:w==q?2:w==(q^p)?3:4;if(h==4)continue;
      size_t i=a.ty;a.f=h;F.H[i].push_back(a);B[i]|=1u<<a.q;
     }
     bool ok=true;for(U z:B)if(__builtin_popcount(z)<2)ok=false;
     if(!ok)continue;++S.shape;F.run(O);
    }
   }
  }
 }
}
void test(const AT&H,const array<Vec,4>&V,const E20&L,const E20&LT,const vector<array<U,2>>&C,St534&S){
  ++S.low;U t=0;for(auto [a,b]:C)if((t=L.rem(dy(a,b))))break;assert(t);
  map<W,U>M;map<W,vector<Atom>>MM;
  for(auto [a,b]:C){const U u=L.rem(dy(a,b));if(!u)continue;assert(u==t);
    for(U c=1;c<32;c++)if(c!=b){U X=dy(a,c),Y=dy(a,b^c),x=L.rem(X),y=x^t;W k=key(x,y);M[k]|=1;MM[k].push_back({X,0,Y,0,0,0,0});}
    for(U c=1;c<16;c++)if(c!=a){U X=dy(c,b),Y=dy(a^c,b),x=L.rem(X),y=x^t;W k=key(x,y);M[k]|=2;MM[k].push_back({X,0,Y,0,0,0,1});}
  }
  map<W,vector<Atom>>HM;
  for(U i=0;i<4;i++)for(U q=1;q<=3;q++)for(U e:{0u,1u})for(U f:{0u,1u}){
    U a=H[q][i]^(e?au[i]:0), b=(q<<3)^V[q][i]^(f?v[i]:0);
    U X=dy(a,b), Y=dy(a^au[i],b^v[i]), x=L.rem(X),y=L.rem(Y);
    if((x^y) && (x^y)!=t)continue;
    HM[key(x,y)].push_back({X,dy(au[i],v[i]),Y,dy(a,v[i]),q,0,i});
  }
  for(const auto &[k,f]:M){++S.wrong;if(f!=3)continue;++S.bad;
    array<U,4>J{};E20 Y=LT;vector<Atom>GH;
    for(W d:array<W,2>{0,k}){auto it=HM.find(d);if(it==HM.end())continue;
      for(auto x:it->second){J[x.ty]|=1u<<x.q;Y.ins(x.d);GH.push_back(x);}
    }
    bool ok=true;for(U j:J)if(__builtin_popcount(j)<2)ok=false;
    if(!ok)continue;++S.geom;
    if(Y.r<20)continue;++S.full;replay(L,LT,C,GH,MM[k],S);
  }
}
void chart(const AT&H,const array<Vec,4>&V,bool dependent,const array<U,2>&Tail,St534&S){
  ++S.charts;E20 LT;array<U,8>X{};vector<array<U,2>>C;
  for(U i=0;i<4;i++)LT.ins(dy(au[i],v[i]));
  for(U i=0;i<(dependent?3:4);i++)for(U s=0;s<2;s++){
    U q=1u<<s;U u=dy(au[i],(q<<3)^V[q][i])^dy(H[q][i],v[i]);assert(pi(u)==1u<<(i+4*s));X[i+4*s]=u;LT.ins(u);
  }
  if(dependent)for(U s=0;s<2;s++){U u=dy(8,1u<<(s+3))^Tail[s];assert(pi(u)==1u<<(3+4*s));X[3+4*s]=u;LT.ins(u);}
  assert(LT.r==12);E P;set<U>D;
  for(U a=1;a<16;a++)for(U b=1;b<32;b++)if(!LT.rem(dy(a,b))){
    C.push_back({a,b});U t=pi(dy(a,b));if(t){D.insert(t);P.ins(t);}
  }assert(P.r==8);
  set<array<U,8>>current,next;current.insert(array<U,8>{});
  for(int k=0;k<7;k++){
    next.clear();
    for(auto R:current)for(U p:D){E U0;U0.P=R;U0.r=k;U0.ins(p);if(U0.r==k+1)next.insert(rref(U0.P));}
    current.swap(next);
  }
  cout<<"GRAPH "<<S.charts<<" dependent "<<dependent<<" rankone "<<C.size()<<" radical "<<D.size()<<" old "<<current.size()<<endl;
  for(const auto&R:current){E20 L;for(U i=0;i<4;i++)L.ins(dy(au[i],v[i]));for(U p:R)if(p)L.ins(lift(X,p));
    assert(L.r==11);test(H,V,L,LT,C,S);}
}
int main(){
 setup();St534 S;string line;regex get("[0-9]+");
 while(getline(cin,line)){
  bool dep=line.starts_with("CIRCUIT alpha ");
  if(!dep&&!line.starts_with("WITNESS alpha "))continue;
  vector<U>Z;for(sregex_iterator i(line.begin(),line.end(),get),j;i!=j;i++)Z.push_back(stoul(i->str()));
  assert(Z.size()==(dep?15:13));AT H{};array<Vec,4>V{};
  for(U i=0;i<4;i++){H[1][i]=Z[2*i];H[2][i]=Z[2*i+1];H[3][i]=H[1][i]^H[2][i];}
  V[1]=B[Z[8]];V[2]=B[Z[9]];V[3]=B[Z[8]^Z[9]];au[3]=dep?7:8;
  chart(H,V,dep,dep?array<U,2>{Z[10],Z[11]}:array<U,2>{0,0},S);
 }
 cout<<"SUMMARY charts "<<S.charts<<" low "<<S.low<<" K "<<S.wrong<<" bad "<<S.bad<<" geom "<<S.geom<<" rank8 "<<S.full<<" old "<<S.old<<" ortho "<<S.orth<<" raw "<<S.raw<<" shape "<<S.shape<<" highnodes "<<S.hn<<" high8 "<<S.h8<<" surviving "<<S.ok<<endl;
}
