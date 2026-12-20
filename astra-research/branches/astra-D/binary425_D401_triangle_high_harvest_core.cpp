#define D282_LIBRARY
#include "binary425_D282_two_mixed_seed_completion_search.cpp"
using std::array;
using std::vector;
struct Cut{
 U s;
 vector<LPair>B;
 vector<LPair>O;
};
struct Lift{
 bool A=false,B=false;
 ABslot a{},b{};
};
array<int,2>others(int c){if(c==0)return {1,2};if(c==1)return {0,2};return {0,1};}
ABslot construct(int c,bool row,LPair P,LPair Q){
 U a=0,u=0,v=0,b=0;
 if(c==0){
   if(row){u=P.a;v=P.b;b=P.b^Q.b;}
   else{u=P.a;a=P.a^Q.a;v=P.b;}
 }else if(c==1){
   if(row){a=P.a;b=P.b;v=P.b^Q.b;}
   else{a=P.a;u=P.a^Q.a;b=P.b;}
 }else{
   if(row){a=u=P.a;b=P.b;v=Q.b;}
   else{a=P.a;u=Q.a;b=v=P.b;}
 }
 auto z=slot(LA(a,1)^LA(u,2),LB(v,1)^LB(b,2));
 auto [i,j]=others(c);
 assert(z.x[c]==0&&z.x[i]==P.x&&z.x[j]==Q.x);
 assert(__builtin_popcount(z.a)>0&&__builtin_popcount(z.b)>0);
 return z;
}
Lift mix(int c,const Cut&R,const Cut&S){
 Lift L;
 for(auto p:R.O)for(auto q:S.O){
  if(!L.A&&p.a==q.a&&p.b!=q.b){L.A=true;L.a=construct(c,true,p,q);}
  if(!L.B&&p.b==q.b&&p.a!=q.a){L.B=true;L.b=construct(c,false,p,q);}
 }
 return L;
}
struct Solve359{
 uint64_t charts=0,signs=0,pass=0,full=0;
 map<int,uint64_t>hist;
 bool probe(const array<Physical,3>&L,Alg&O){
  array<vector<LPair>,3>B;
  array<vector<Cut>,3>C;
  Physical T;
  for(int c=0;c<3;c++){
   for(U x:L[c].B)T.insert(x);
   for(auto t:universe){U v=0;if(L[c].coord(t.x,v))B[c].push_back(t);}
   for(U s=1;s<(1u<<L[c].B.size());s++){
    Cut Q{s,{},{}};Physical K;
    for(auto t:B[c]){
      U w=0;assert(L[c].coord(t.x,w));
      if(__builtin_parity(w&s))Q.O.push_back(t);
      else if(K.insert(t.x))Q.B.push_back(t);
    }
    if(K.B.size()+1==L[c].B.size())C[c].push_back(Q);
   }
   if(C[c].empty())return false;
  }
  assert(T.B.size()==13);
  auto H=rectangles(L,B);
  array<vector<Lift>,3> table;
  for(int c=0;c<3;c++){
   auto [i,j]=others(c);
   for(const auto&A:C[i])for(const auto&B:C[j])table[c].push_back(mix(c,A,B));
  }
  for(size_t a=0;a<C[0].size();a++)for(size_t b=0;b<C[1].size();b++)for(size_t c=0;c<C[2].size();c++){
    ++signs;const auto X=table[0][b*C[2].size()+c],Y=table[1][a*C[2].size()+c],Z=table[2][a*C[1].size()+b];
    if((!X.A&&!X.B)||(!Y.A&&!Y.B)||(!Z.A&&!Z.B))continue;
    int doubles=(X.A&&X.B)+(Y.A&&Y.B)+(Z.A&&Z.B);
    if(doubles<2)continue;
    ++pass;const auto G=C[0][a],J=C[1][b],K=C[2][c];
    auto T0=T;vector<ABslot>Q;
    for(const auto&h:H){
     U p=0,q=0,r=0;
     assert(L[0].coord(h.x[0],p)&&L[1].coord(h.x[1],q)&&L[2].coord(h.x[2],r));
     if(__builtin_parity((p&G.s)|((q&J.s)<<8)|((r&K.s)<<16)))continue;
     if(!T0.insert(h.z))continue;
     Q.push_back(slot(LA(h.a,1)^LA(h.u,2),LB(h.v,1)^LB(h.b,2)));
    }
    hist[Q.size()]++;
    if(Q.size()>=4){
      cout<<"TRI_HIGH "<<Q.size()<<' '<<G.s<<' '<<J.s<<' '<<K.s<<endl;
      for(int c=0;c<3;c++){cout<<"LANE "<<c;for(U x:L[c].B)cout<<' '<<x;cout<<endl;}
      for(auto t:Q)cout<<"HIGH "<<t.a<<' '<<t.b<<endl;
      for(const auto&A:{X,Y,Z})cout<<"MIX "<<A.A<<' '<<A.B<<' '<<A.a.a<<' '<<A.a.b<<' '<<A.b.a<<' '<<A.b.b<<endl;
    }
    if(Q.size()!=7)continue;
    ++full;int d=0;
    for(const auto&A:{X,Y,Z}){
     if(A.A&&A.B&&d<2){Q.push_back(A.a);Q.push_back(A.b);++d;}
     else Q.push_back(A.A?A.a:A.b);
    }
    assert(Q.size()==12);
    return build32({G.B,J.B,K.B},Q,O);
  }
  return false;
 }
};
#ifndef D359_LIBRARY
int main(){
 ios::sync_with_stdio(false);int n=0,scope=0;string l;Solve359 S;
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 set<array<array<U,20>,3>> seen;
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   n++;int hi=0;
   for(auto t:T){auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);hi+=(a&&u&&a!=u)+(v&&b&&v!=b);}
   if(hi!=14)continue;
   assert(replay(T));++scope;
   array<Physical,3>L;
   vector<Rect> high;
   for(auto t:T){
      auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);
      if(a&&u&&a!=u){assert(v&&b&&v!=b);high.push_back({a,b,u,v,{pm(a,b),pm(u,v),pm(a^u,b^v)},pm(a,v)});}
      else{
       assert(!(v&&b&&v!=b));
       U p=(a?1:0)|(u?2:0),q=(v?1:0)|(b?2:0);
       assert(__builtin_parity(p&q));
       U d=(p&1?q:0)^((p&2?q:0)<<2);d=min(d,d^9u);
       int h=d==3?0:d==5?1:2;assert(d==1||d==3||d==5);
       L[h].insert(pm(a?a:u,v?v:b));
      }
   }
   assert(high.size()==7);
   Physical K;
   array<array<U,20>,3> signature{};
   for(int h=0;h<3;h++){
      for(U x:L[h].B)K.insert(x);
      for(int k=0;k<20;k++)if(L[h].E[k]){auto M=L[h];for(int j=k-1;j>=0;j--)if(L[h].E[j]&&(M.E[k]>>j&1))M.E[k]^=L[h].E[j];signature[h][k]=M.E[k];}
      for(auto t:high){U z=0;assert(L[h].coord(t.x[h],z));}
   }
   assert(K.B.size()==13);for(auto t:high)assert(K.insert(t.z));assert(K.B.size()==20);
   if(!seen.insert(signature).second)continue;
   ++S.charts;Alg O;
   if(S.probe(L,O)){
     cout<<"SUCCESS seed "<<n-1<<" rank "<<O.size()<<endl;
     for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
   }
 }
 cout<<"SUMMARY inputs "<<n<<" scope "<<scope<<" charts "<<S.charts<<" sign triples "<<S.signs<<" feasible mixed triangle "<<S.pass<<" exact lifts "<<S.full<<endl;
 for(auto [k,v]:S.hist)cout<<"high quotient rank "<<k<<" count "<<v<<'\n';
}
#endif
