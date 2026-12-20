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


struct St534{uint64_t read=0,charts=0,low=0,flags=0,raw10=0,nodes=0,full10=0;};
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


struct E21{array<U,21>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);assert(j<21);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}};
struct H10{Atom a;U w;};
int MODE=0;
struct Lift{
 const E20&L;St534&S;
 vector<H10>H;
 Lift(const E20&L,St534&S):L(L),S(S){}
 void high(size_t i,const E21&D,Three C){
  ++S.nodes;if(D.r==10){++S.full10;if(S.full10<=25)cout<<"TEN-COLOR strip "<<S.charts<<" old "<<S.low<<" total "<<C.R.r<<endl;return;}
  if(H.size()-i < (size_t)(10-D.r))return;
  E21 P=D;for(size_t j=i;j<H.size();j++)P.ins(H[j].w);if(P.r<10)return;
  for(size_t j=i;j<H.size();j++){
   E21 R=D;R.ins(H[j].w);if(R.r==D.r)continue;
   Three V=C;if(!V.add(H[j].a,L))continue;
   high(j+1,R,V);
  }
 }
};
void test(const E20&L,const E20&LT,const vector<array<U,2>>&C,const vector<Atom>&H,St534&S){
  ++S.low;U t=0;for(auto [a,b]:C)if((t=L.rem(dy(a,b))))break;assert(t);
  vector<H10>clean;map<U,vector<H10>>dirty;
  for(Atom a:H){
    U x=L.rem(a.x),y=L.rem(a.y),v=L.rem(a.c),g=L.rem(a.d);
    if(!x&&!y&&!v){clean.push_back({a,g});continue;}
    if((x^y)!=t||v!=(MODE?0:t)||!LT.rem(x))continue;
    a.f=1;dirty[x].push_back({a,g|(1u<<20)});
  }
  for(const auto &[g,V]:dirty){
    ++S.flags;E21 P;for(const auto&a:clean)P.ins(a.w);for(const auto&a:V)P.ins(a.w);if(P.r!=10){assert(P.r<10);continue;}++S.raw10;if(S.raw10<=25)cout<<"TEN-RANK "<<S.charts<<" old "<<S.low<<" flag "<<g<<" menus "<<clean.size()<<' '<<V.size()<<endl;
    Lift Z(L,S);Z.H=clean;Z.H.insert(Z.H.end(),V.begin(),V.end());Z.high(0,E21{},Three{});
  }
}
array<U,20> rref20(array<U,20>R){for(int j=0;j<20;j++)if(R[j])for(int i=j+1;i<20;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
void sub(size_t i,const vector<U>&Z,E20 L,set<array<U,20>>&S){
 if(L.r==11){S.insert(rref20(L.P));return;}
 if(Z.size()-i < (size_t)(11-L.r))return;
 for(size_t j=i;j<Z.size();j++)if(L.rem(Z[j])){E20 R=L;R.ins(Z[j]);sub(j+1,Z,R,S);}
}
void chart(const E20&LT,const vector<array<U,2>>&C,St534&S){
  ++S.charts;vector<U>Z;vector<Atom>H;
  for(auto [u,v0]:C){
   U clean=dy(u,v0);Z.push_back(clean);
   for(U a=1;a<16;a++)if(a!=u)for(U b=1;b<32;b++)if(b!=v0){
    U d=dy(a,v0);if(LT.rem(d^dy(u,b)))continue;
    H.push_back({dy(a,b),clean,dy(a^u,b^v0),d,0,0,0});
   }
  }
  set<array<U,20>>W;sub(0,Z,E20{},W);
  for(auto P:W){E20 L;L.P=P;L.r=11;test(L,LT,C,H,S);}
  if(S.charts%32==0)cout<<"progress read "<<S.read<<" unique "<<S.charts<<" old "<<S.low<<" flags "<<S.flags<<" rank10 "<<S.raw10<<" nodes "<<S.nodes<<" full "<<S.full10<<endl;
}
int main(int argc,char**argv){
 if(argc>1)MODE=stoi(argv[1]);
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
 cout<<"SUMMARY read "<<S.read<<" charts "<<S.charts<<" old "<<S.low<<" flags "<<S.flags<<" rank10 "<<S.raw10<<" nodes "<<S.nodes<<" full "<<S.full10<<endl;
}
