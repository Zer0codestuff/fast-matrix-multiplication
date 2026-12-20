#define D359_LIBRARY
#include "binary425_D359_d19_triangle_from_rank33_palettes.cpp"
using TS=array<Physical,3>;
using Key=array<array<U,20>,3>;
Key canon(const TS&T){
 Key K{};
 for(int c=0;c<3;c++)for(int k=0;k<20;k++)if(T[c].E[k]){
  U z=T[c].E[k];for(int j=k-1;j>=0;j--)if(z>>j&1)z^=K[c][j];K[c][k]=z;
 }
 return K;
}
ABslot ortho(int m,LPair x){
 for(U p=1;p<4;p++)for(U q=1;q<4;q++)if(!__builtin_parity(p&q)){
  auto Z=slot(LA(x.a,p),LB(x.b,q));auto [i,j]=others(m);
  if(Z.x[m]==0&&Z.x[i]==x.x&&Z.x[j]==x.x)return Z;
 }
 abort();
}
struct Probe{
 uint64_t charts=0,sign=0,pass=0,full=0;
 map<int,uint64_t>hist;
 bool run(const TS&T,int m,LPair x,LPair y,Alg&O){
  ++charts;
  array<vector<LPair>,3>B;
  array<vector<Cut>,3>C;
  Physical all;
  for(int c=0;c<3;c++){
   auto [i,j]=others(m);U z=0,w0=0;if(c==m){assert(T[c].coord(x.x,z)&&T[c].coord(y.x,w0));}else assert(T[c].coord(c==i?y.x:x.x,z));
   for(U q:T[c].B)all.insert(q);
   for(auto t:universe){U w=0;if(T[c].coord(t.x,w))B[c].push_back(t);}
   for(U p=1;p<(1u<<T[c].B.size());p++){
    if(!__builtin_parity(p&z)||(c==m&&!__builtin_parity(p&w0)))continue;
    Cut Q{p,{},{}};Physical K;
    for(auto t:B[c]){U w=0;assert(T[c].coord(t.x,w));if(__builtin_parity(p&w))Q.O.push_back(t);else if(K.insert(t.x))Q.B.push_back(t);}
    if(K.B.size()+1==T[c].B.size())C[c].push_back(Q);
   }
  }
  assert(all.B.size()==11);
  auto H=rectangles(T,B);
  if(H.size()<9)return false;
  struct High{ABslot a;array<U,3>w;};vector<High> J;
  for(const auto&h:H){High t{slot(LA(h.a,1)^LA(h.u,2),LB(h.v,1)^LB(h.b,2)),{}};for(int c=0;c<3;c++)assert(T[c].coord(h.x[c],t.w[c]));J.push_back(t);}
  for(const auto&P:C[0])for(const auto&Q:C[1])for(const auto&R:C[2]){
   ++sign;array<const Cut*,3>L{&P,&Q,&R};array<Lift,3>X;
   auto [i,j]=others(m);X[m]=mix(m,*L[i],*L[j]);
   if(!X[m].A&&!X[m].B)continue;++pass;
   Physical E=all;vector<ABslot>Y;
   for(const auto&t:J){if(__builtin_parity(t.w[0]&P.s)^__builtin_parity(t.w[1]&Q.s)^__builtin_parity(t.w[2]&R.s))continue;
    if(E.insert(t.a.z))Y.push_back(t.a);
    if(Y.size()==9)break;
   }
   ++hist[Y.size()];if(Y.size()!=9)continue;++full;
   Y.push_back(ortho(i,x));Y.push_back(ortho(j,y));Y.push_back(X[m].A?X[m].a:X[m].b);
   return build32({P.B,Q.B,R.B},Y,O);
  }
  return false;
 }
};
#ifndef D368_LIBRARY
int main(){
 ios::sync_with_stdio(false);
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 string l;uint64_t n=0,scope=0,good=0;Probe P;set<Key>seen;
 while(getline(cin,l)){
  if(!l.starts_with("NEUTRAL "))continue;
  Alg A(33);for(auto&t:A){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
  ++n;TS L;vector<ABslot>H;bool viable=true;
  for(auto t:A){auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);int h=(a&&u&&a!=u)+(v&&b&&v!=b);
   if(h==2){H.push_back(slot(t[0],t[1]));continue;}if(h){viable=false;break;}
   U p=(a?1:0)|(u?2:0),q=(v?1:0)|(b?2:0);if(!__builtin_parity(p&q)){viable=false;break;}
   U z=(p&1?q:0)^((p&2?q:0)<<2);z=min(z,z^9u);assert(z==1||z==3||z==5);int c=z==3?0:z==5?1:2;L[c].insert(pm(a?a:u,v?v:b));
  }
  if(!viable||H.size()!=9)continue;++scope;assert(replay(A));
  array<int,3>d{};Physical E;for(int c=0;c<3;c++){d[c]=int(L[c].B.size());for(U z:L[c].B)E.insert(z);}sort(d.begin(),d.end());
  if(d!=array<int,3>{4,4,5}||E.B.size()!=11)continue;
  if(!seen.insert(canon(L)).second)continue;
  for(int m=0;m<3;m++){
   auto [i,j]=others(m);for(auto t:universe)for(auto u:universe){U z=0,w=0;if(t.x==u.x||!L[j].coord(t.x,z)||!L[m].coord(t.x,w)||!L[i].coord(u.x,z)||!L[m].coord(u.x,w))continue;++good;
    Alg O;if(P.run(L,m,t,u,O)){cout<<"SUCCESS input "<<n<<" missing "<<m<<" rank "<<O.size()<<endl;for(auto u:O)cout<<u[0]<<' '<<u[1]<<' '<<u[2]<<'\n';return 0;}
   }
  }
 }
 cout<<"SUMMARY input "<<n<<" scope "<<scope<<" palettes "<<seen.size()<<" eligible "<<good<<" charts "<<P.charts<<" signs "<<P.sign<<" pass "<<P.pass<<" exact "<<P.full<<endl;
 for(auto [k,v]:P.hist)cout<<"high rank "<<k<<" count "<<v<<endl;
}

#endif
