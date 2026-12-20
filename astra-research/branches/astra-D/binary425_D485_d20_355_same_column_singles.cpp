#include "binary425_D455_one_double_triangle_exact.cpp"
#include <fstream>
#include <regex>
using TS=array<Physical,3>;using Key=array<array<U,20>,3>;
Key canon478(const TS&T){Key K{};for(int c=0;c<3;c++)for(int k=0;k<20;k++)if(T[c].E[k]){U z=T[c].E[k];for(int j=k-1;j>=0;j--)if(z>>j&1)z^=K[c][j];K[c][k]=z;}return K;}
struct H478{array<int,3>x;U z;};
struct Cand478{vector<array<int,3>> z;U d;};
struct Count478{uint64_t strips=0,charts=0,trans=0,menu=0,anchors=0,nodes=0,seven=0,pad=0,full=0;};
struct S478{
 Physical L;array<U,3>G;
 vector<LPair>B;vector<int>fibre;
 vector<H478>H;vector<Cand478>C;
 set<Key>seen;
 Count478&S;Solve455&G0;Alg&o;
 array<int,3>occ{};
 S478(Physical L,array<U,3>g,Count478&S,Solve455&G0,Alg&o):L(L),G(g),S(S),G0(G0),o(o){
  map<U,int>I;
  for(auto t:universe)if(!L.rem(t.x)){I[t.x]=B.size();if(t.b==1)fibre.push_back(B.size());B.push_back(t);}
  assert(fibre.size()==7);
  for(int i=0;i<int(B.size());i++)for(int j=i+1;j<int(B.size());j++){
   const auto a=B[i],b=B[j];if(a.a==b.a||a.b==b.b)continue;
   auto f=I.find(pm(a.a^b.a,a.b^b.b));if(f==I.end()||f->second<=j)continue;
   U z=L.rem(pm(a.a,b.b));if(z)H.push_back({{i,j,f->second},z});
  }
 }
 bool finish(TS T,Physical P){
  if(!seen.insert(canon478(T)).second)return false;
  int lane=T[1].B.size()<5?1:T[2].B.size()<5?2:0;
  if(!lane){assert(P.B.size()==13);++S.full;return G0.probe(T,o);}
  set<U>seen0;
  for(auto b:B){const U x=T[lane].rem(b.x);if(!P.rem(b.x)||!seen0.insert(x).second)continue;
   auto P1=P;auto L=T;assert(P1.insert(b.x)&&L[lane].insert(b.x));++S.pad;
   if(finish(L,P1))return true;
  }
  return false;
 }
 bool dfs(size_t lo,TS T,Physical P,Physical Q){
  ++S.nodes;
  if(Q.B.size()==7){++S.seven;return finish(T,P);}
  Physical V=Q;for(size_t i=lo;i<C.size();i++)V.insert(C[i].d);if(V.B.size()<7)return false;
  for(size_t i=lo;i+7-Q.B.size()<=C.size();i++){
   auto Q1=Q;if(!Q1.insert(C[i].d))continue;
   for(auto z:C[i].z){
    if(occ[z[0]]==(z[0]==0?1:3))continue;
    auto T1=T;auto P1=P;bool ok=true;
    for(int j=1;j<=2;j++)if(T1[j].insert(B[z[j]].x)){if(T1[j].B.size()>5||!P1.insert(B[z[j]].x)){ok=false;break;}}
    if(!ok)continue;++occ[z[0]];
    const bool yes=dfs(i+1,T1,P1,Q1);--occ[z[0]];
    if(yes)return true;
   }
  }
  return false;
 }
 bool run(){
  for(int g:fibre)for(int p=0;p<int(B.size());p++)if(B[p].b!=1)for(int q=p+1;q<int(B.size());q++)if(B[q].b!=1){
   const auto e=B[g],u=B[p],v=B[q];Physical W,Y;
   if(!W.insert(e.a)||!W.insert(u.a)||!W.insert(v.a))continue;
   if(!Y.insert(e.b)||!Y.insert(u.b)||!Y.insert(v.b))continue;
   ++S.charts;array<int,3> tags{g,p,q};TS T;
   for(int a:tags)assert(T[0].insert(B[a].x));
   C.clear();Physical P;
   array<Physical,3> R;
   for(const auto&h:H){
    Cand478 t{{},h.z};
    for(int j=0;j<3;j++)for(int i=0;i<3;i++)if(h.x[i]==tags[j]){
     const int b=h.x[(i+1)%3],c=h.x[(i+2)%3];t.z.push_back({j,b,c});t.z.push_back({j,c,b});R[j].insert(h.z);
    }
    if(!t.z.empty()){P.insert(h.z);C.push_back(t);}
   }
   if(P.B.size()!=7||R[0].B.empty()||R[1].B.size()<3||R[2].B.size()<3)continue;
   ++S.menu;
   for(size_t i=0;i<fibre.size();i++)for(size_t j=i+1;j<fibre.size();j++){
    const auto a=B[fibre[i]],b=B[fibre[j]];Physical S0;
    if(!S0.insert(e.a)||!S0.insert(a.a)||!S0.insert(b.a))continue;
    TS T1=T;auto E=T[0];assert(T1[1].insert(a.x)&&T1[2].insert(b.x)&&E.insert(a.x)&&E.insert(b.x));++S.anchors;
    if(dfs(0,T1,E,{}))return true;
   }
  }
  return false;
 }
};
int main(){
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 set<array<U,20>>seen;Count478 S;Solve455 F;Alg O;string line;
 const regex nums("[0-9]+");
 while(getline(cin,line))if(line.starts_with("CLEAN7_BFIBRE3 ")){
  string text=line.substr(line.find("normal ")+7);text=text.substr(0,text.find(" HIGH"));
  vector<U>V;for(sregex_iterator i(text.begin(),text.end(),nums),j;i!=j;i++)V.push_back(stoul(i->str()));
  assert(V.size()==22);Physical T;array<U,3>Gh{};int n=0;Physical F0;
  U W=V[0],alpha=V[1],outside=1u<<__builtin_ctz(W);
  for(U v=1;v<16;v++)if(!__builtin_parity(v&W)&&F0.insert(v)){assert(n<3&&T.insert(pm(v,1)));Gh[n++]=v;}
  assert(n==3);
  for(int j=0;j<10;j++)assert(T.insert(pm(V[3+2*j],V[2+2*j]<<1)^((alpha>>j&1)?pm(outside,1):0u)));
  assert(T.B.size()==13);array<U,20>K{};
  for(int k=0;k<20;k++)if(T.E[k]){U z=T.E[k];for(int j=k-1;j>=0;j--)if(z>>j&1)z^=K[j];K[k]=z;}
  if(!seen.insert(K).second)continue;++S.strips;
  S478 P(T,Gh,S,F,O);
  if(P.run()){
   cout<<"EXACT_SUCCESS_TERMS "<<O.size()<<endl;for(auto u:O)cout<<u[0]<<' '<<u[1]<<' '<<u[2]<<'\n';return 0;
  }
  if(S.strips%10==0)cout<<"progress strips "<<S.strips<<" charts "<<S.charts<<" menus "<<S.menu<<" nodes "<<S.nodes<<" seven "<<S.seven<<" full "<<S.full<<" signhits "<<F.pass<<endl;
 }
 cout<<"SUMMARY strips "<<S.strips<<" charts "<<S.charts<<" menus "<<S.menu<<" anchors "<<S.anchors<<" nodes "<<S.nodes<<" seven "<<S.seven<<" pads "<<S.pad<<" full "<<S.full<<" signs "<<F.signs<<" signhits "<<F.pass<<" basis7 "<<F.pre<<" exact "<<F.full<<endl;
}
