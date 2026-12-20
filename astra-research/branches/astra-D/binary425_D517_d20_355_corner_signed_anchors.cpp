#include "binary425_D455_one_double_triangle_exact.cpp"
using T3=array<U,3>;using TS=array<Physical,3>;using Key=array<array<U,20>,3>;
Key canon(const TS&T){Key K{};for(int c=0;c<3;c++)for(int k=0;k<20;k++)if(T[c].E[k]){U z=T[c].E[k];for(int j=k-1;j>=0;j--)if(z>>j&1)z^=K[c][j];K[c][k]=z;}return K;}
bool ind(U a,const T3&X,int k){Physical L;L.insert(a);for(int j=0;j<k;j++)if(!L.insert(X[j]))return false;return true;}
vector<T3> reps(int n,bool sortGroup){
 vector<array<U,5>>G;if(n==4)for(U a=8;a<16;a++)G.push_back({1,2,4,a,0});else for(U a=8;a<32;a++)for(U b=8;b<32;b++)if((a>>3)!=(b>>3))G.push_back({1,2,4,a,b});
 set<T3>A;for(U u=1;u<(1u<<n);u++)for(U v=1;v<(1u<<n);v++)for(U w=1;w<(1u<<n);w++){T3 p{u,v,w};if((!sortGroup||is_sorted(p.begin(),p.end()))&&ind(1,p,3))A.insert(p);}
 vector<T3>B;while(!A.empty()){auto t=*A.begin();B.push_back(t);for(const auto&g:G){T3 q{};for(int i=0;i<3;i++)for(U x=t[i];x;x&=x-1)q[i]^=g[__builtin_ctz(x)];if(sortGroup)sort(q.begin(),q.end());A.erase(q);}}
 return B;
}
vector<LPair> atoms(const Physical&S){
 vector<LPair>B;for(auto u:universe){U z=0;if(S.coord(u.x,z))B.push_back(u);}return B;
}
bool coarse(const TS&S){array<vector<LPair>,3>B;for(int i=0;i<3;i++)B[i]=atoms(S[i]);int d=0;
 for(int h=0;h<3;h++){auto [i,j]=others(h);bool A=false,C=false;for(auto a:B[i])for(auto b:B[j]){A|=a.a==b.a&&a.b!=b.b;C|=a.b==b.b&&a.a!=b.a;}if(!A&&!C)return false;d+=A&&C;}
 return d>=1;
}
bool cornerwidth(const Physical&P){
 Physical A,B;for(U u:P.B){A.insert(u&~(31u<<5));B.insert(u&~(2u|(2u<<5)|(2u<<10)|(2u<<15)));}
 return A.B.size()+2>=P.B.size()&&B.B.size()+2>=P.B.size();
}
struct Signed517{
 array<U,20>P{};
 bool add(U a,bool b){U v=a|(U(b)<<20);while(U x=v&((1u<<20)-1)){int k=31-__builtin_clz(x);if(P[k])v^=P[k];else{P[k]=v;return true;}}return v==0;}
};
struct Probe{
 Solve455 G;
 uint64_t charts=0,base=0,rank3=0,rank4=0,rank5=0,midpad=0,p1=0,p2=0,cleanpad=0,full=0,screen=0;
 map<int,uint64_t>hist;
 set<Key>seen;
 set<tuple<Key,array<U,20>,U,U>> seenmid;
 array<U,3>first1{},first2{};
 Alg O;
 bool finish(TS S){
  if(!seen.insert(canon(S)).second)return false;
  if(S[2].B.size()==5){++full;Physical N;for(auto T:S)for(U x:T.B)N.insert(x);if(!cornerwidth(N))return false;
   Physical a,b;for(auto u:atoms(S[1]))a.insert(u.b);for(auto u:atoms(S[2]))b.insert(u.b);
   if(a.B.size()<4||b.B.size()<4||(a.B.size()==5&&b.B.size()==5)||!coarse(S))return false;
   ++screen;return G.probe(S,O);
  }
  Physical J;for(auto&f:S)for(U x:f.B)J.insert(x);assert(J.B.size()==8+S[2].B.size());
  set<U>seen0;
  for(auto u:universe){U z=S[2].rem(u.x);if(!z||!J.rem(u.x)||!seen0.insert(z).second)continue;
   auto T=S;assert(T[2].insert(u.x));++cleanpad;if(finish(T))return true;
  }
  return false;
 }
 bool fullmid(const TS&S,const array<U,3>&Z,U anchor1,U anchor2){
  auto B=atoms(S[1]);Physical vb;for(auto u:B)vb.insert(u.b);if(vb.B.size()<4)return false;
  vector<U>cuts;U g1=0;assert(S[1].coord(anchor1,g1));
  for(U s=1;s<32;s++)if(__builtin_parity(s&g1)){
   Physical L;for(auto u:B){U z=0;assert(S[1].coord(u.x,z));if(!__builtin_parity(z&s))L.insert(u.x);}if(L.B.size()==4)cuts.push_back(s);
  }
  if(cuts.empty())return false;
  Physical P0;for(int c=0;c<2;c++)for(U u:S[c].B)P0.insert(u);assert(P0.B.size()==8);
  struct St{Physical P,E,K;vector<U> aa,vv;Signed517 cut;U alpha;};
  St A{P0,P0,S[2],{},{},{},0};for(U r:S[2].B){if(!A.P.insert(r)||!A.E.insert(r))return false;}
  if(!cornerwidth(A.P))return false;
  auto D=A.P;for(U z:Z)if(!D.insert(z))return false;
  array<U,20> key{};for(int k=0;k<20;k++)if(D.E[k]){U z=D.E[k];for(int j=k-1;j>=0;j--)if(z>>j&1)z^=key[j];key[k]=z;}
  if(!seenmid.insert({canon(S),key,anchor1,anchor2}).second)return false;
  A.E=D;
  auto insert=[&](St&F,int tag,LPair t){U a=1u<<tag,b=a;Physical U0,V0;U0.insert(a);V0.insert(b);for(U x:F.aa)U0.insert(x);for(U y:F.vv)V0.insert(y);
   if(!U0.insert(t.a)||!V0.insert(t.b))return false;
   U x=pm(a^t.a,b^t.b),z=pm(a,t.b),m=0;assert(S[1].coord(t.x,m));if(!F.cut.add(x,(tag==1)^__builtin_parity(F.alpha&m)))return false;
   if(F.K.insert(x)){if(F.K.B.size()>5||!F.P.insert(x)||!F.E.insert(x)||!cornerwidth(F.P))return false;}
   if(!F.E.insert(z))return false;F.aa.push_back(t.a);F.vv.push_back(t.b);return true;};
  auto group=[&](auto&&self,St X,int tag,int left,int pos,int final_count)->bool{
   if(!left){if(tag==1){++p1;X.aa.clear();X.vv.clear();return self(self,X,2,final_count,0,0);}++p2;TS T=S;T[2]=X.K;return finish(T);}
   for(int j=pos;j+left<=int(B.size());j++){auto Q=X;if(insert(Q,tag,B[j])&&self(self,Q,tag,left-1,j+1,final_count))return true;}
   return false;
  };
  for(U alpha:cuts){
   auto T=A;T.alpha=alpha;bool good=T.cut.add(anchor2,1);
   for(int j=0;j<3&&good;j++){U w=0;assert(S[1].coord(first1[j],w));good=T.cut.add(first2[j],__builtin_parity(alpha&w));}
   if(!good)continue;
   for(int m=1;m<=2;m++)if(group(group,T,1,m,0,4-m))return true;
  }
  return false;
 }
 bool middle(TS S,const array<U,3>&Z,U g1,U g2,int minmid){
  if(S[1].B.size()==5)return fullmid(S,Z,g1,g2);
  if(int(S[1].B.size())<minmid)return false;
  Physical P;for(const auto&t:S)for(U x:t.B)P.insert(x);assert(P.B.size()==3+S[1].B.size()+S[2].B.size());
  for(U z:Z)assert(P.insert(z));
  set<U>seen0;
  for(auto t:universe){U z=S[1].rem(t.x);if(!z||!P.rem(t.x)||!seen0.insert(z).second)continue;
   TS T=S;T[1].insert(t.x);++midpad;if(middle(T,Z,g1,g2,minmid))return true;
  }
  return false;
 }
 bool chart(T3 a,T3 b,int s,int minmid){
  ++charts;seenmid.clear();TS L;Physical P;
  for(int u=0;u<3;u++){U w=1u<<u;L[0].insert(pm(w,w));assert(P.insert(pm(w,w)));}
  array<U,3>Z{};
  for(int i=0;i<3;i++){
   U x=pm(a[i],b[i]),y=pm(1^a[i],1^b[i]);first1[i]=x;first2[i]=y;
   if(!P.insert(x)||!P.insert(y))return false;assert(L[1].insert(x)&&L[2].insert(y));Z[i]=pm(1,b[i]);
  }
  for(U z:Z)if(!P.insert(z))return false;++base;
  U ghost=1u<<s;set<array<U,5>>dup;
  for(U a=1;a<16;a++)if(a!=ghost)for(U b=1;b<32;b++)if(b!=ghost){
   const U p=pm(ghost,b),q=pm(a,ghost);auto T=L;auto W=P;
   if(T[1].insert(p)&&!W.insert(p))continue;if(T[2].insert(q)&&!W.insert(q))continue;
   if(T[1].B.size()==3)++rank3;else if(T[1].B.size()==4)++rank4;else ++rank5;
   // Do not collapse anchors: different proposed mixed rays in the same middle space can allow different hyperplanes.
   if(middle(T,Z,p,q,minmid))return true;
  }
  return false;
 }
};
int main(int argc,char**argv){
 const int signslot=stoi(argv[1]),minmid=stoi(argv[2]),lo=stoi(argv[3]),hi=stoi(argv[4]),bl=stoi(argv[5]),br=stoi(argv[6]);
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 auto A=reps(4,true),B=reps(5,false);assert(A.size()==40&&B.size()==210);Probe P;
 for(int i=lo;i<int(A.size())&&i<hi;i++){
  for(int j=bl;j<br&&j<int(B.size());j++){
   if(j%10==0)cout<<"progress_inner "<<i<<' '<<j<<" charts "<<P.charts<<" pads "<<P.midpad<<" stages "<<P.p1<<' '<<P.p2<<" final "<<P.full<<endl;
   if(P.chart(A[i],B[j],signslot,minmid)){
   cout<<"EXACT_SUCCESS_TERMS "<<P.O.size()<<endl;for(auto u:P.O)cout<<u[0]<<' '<<u[1]<<' '<<u[2]<<'\n';return 0;
  }}
  cout<<"progress "<<i+1<<" charts "<<P.charts<<" base "<<P.base<<" middle "<<P.rank3<<' '<<P.rank4<<' '<<P.rank5<<" pads "<<P.midpad<<" stages "<<P.p1<<' '<<P.p2<<" final "<<P.full<<" screen "<<P.screen<<" passes "<<P.G.pass<<endl;
 }
 cout<<"SUMMARY "<<P.charts<<' '<<P.base<<" middle "<<P.rank3<<' '<<P.rank4<<' '<<P.rank5<<" pads "<<P.midpad<<" stages "<<P.p1<<' '<<P.p2<<" final "<<P.full<<" screen "<<P.screen<<" switches "<<P.G.signs<<" passes "<<P.G.pass<<" basis7 "<<P.G.pre<<" exact "<<P.G.full<<endl;
}
