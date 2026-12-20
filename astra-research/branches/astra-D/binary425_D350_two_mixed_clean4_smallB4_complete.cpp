#define D282_LIBRARY
#include "binary425_D282_two_mixed_seed_completion_search.cpp"
using std::vector;
using std::array;
using p2=array<U,2>;
U span(const vector<U>&V){
 U S=1;for(U x:V){U Q=S;for(U y=Q;y;y&=y-1)S|=1u<<(low(y)^x);}
 return S;
}
struct E350{p2 p,q;U z;LPair w;};
struct St{
 Physical F,E,C;
 vector<LPair>B;
 bool push(E350 h){
   if(C.insert(h.w.x)){
    if(C.B.size()>4||!F.insert(h.w.x)||!E.insert(h.w.x))return false;
    B.push_back(h.w);
   }
   return E.insert(h.z);
 }
};
struct Solve350{
 vector<p2>I,O;
 U AR,BR,g,b1,u,d,b0,b2;
 array<vector<LPair>,2>L;
 vector<E350>H,Q;
 Alg out;
 uint64_t settings=0,local=0,charts=0,passes=0,nodes=0,leaves=0;
 uint64_t pnorm=0,aopts=0,bopts=0;
 bool build(const St&S0){
  ++leaves;auto S=S0;
  for(auto t:universe)if(S.C.B.size()<4&&S.E.insert(t.x)){assert(S.C.insert(t.x));S.B.push_back(t);}
  assert(S.C.B.size()==4&&S.E.B.size()==20);
  vector<array<U,2>>AB;
  U P[3]{3,5,1};
  auto push=[&](U a,U b,U W){for(U p=1;p<4;p++)for(U q=1;q<4;q++){
    U z=(p&1?q:0)^((p&2?q:0)<<2);if(z==W)AB.push_back({LA(a,p),LB(b,q)});
  }};
  auto L0=L;vector<vector<LPair>>R{L0[0],L0[1],S.B};
  for(int h=0;h<3;h++){
   Physical V;
   for(auto [a,b,x]:R[h])if(V.insert(x))for(U W:{P[h],P[h]^9u})push(a,b,W);
  }
  AB.push_back({LA(g,3),LB(b1,1)^LB(b0,2)});
  AB.push_back({LA(g,1)^LA(u,2),LB(d,3)});
  for(auto t:Q)AB.push_back({LA(t.p[0],1)^LA(t.q[0],2),LB(t.q[1],1)^LB(t.p[1],2)});
  assert(AB.size()==32);
  E EV;for(int k=0;k<32;k++)EV.add(dy(AB[k][0],AB[k][1],10),1ull<<k);
  assert(EV.Q.size()==32);
  out.resize(32);for(int k=0;k<32;k++){out[k][0]=AB[k][0];out[k][1]=AB[k][1];}
  for(int a=0;a<4;a++)for(int b=0;b<5;b++){
   V Z;for(int k=0;k<2;k++)Z.set((2*a+k)*10+5*k+b);
   B x=0;assert(EV.solve(Z,x));
   for(B u=x;u;u&=u-1)out[low(u)][2]|=1u<<(4*b+a);
  }
  assert(replay(out));return true;
 }
 bool dfs(size_t lo,const St&S){
  ++nodes;
  if(Q.size()==8)return build(S);
  auto E=S.E;for(size_t j=lo;j<H.size();j++)E.insert(H[j].z);
  if(E.B.size()<S.E.B.size()+8-Q.size())return false;
  for(size_t j=lo;j+8-Q.size()<=H.size();j++){
   auto T=S;if(!T.push(H[j]))continue;
   Q.push_back(H[j]);if(dfs(j+1,T))return true;Q.pop_back();
  }
  return false;
 }
 static U shift(U x,U s,U z){return s>>x&1?x:x^z;}
 bool chart(p2 a,p2 b){
  ++charts;
  const array<p2,3>PP{{{g,b0^b2},a,b}};
  vector<LPair>R;
  St S;
  for(auto t:L[1])if(!S.F.insert(t.x))abort();
  for(auto t:PP){
   U x=pm(t[0],t[1]);if(!S.F.insert(x))return false;
   R.push_back({t[0],t[1],x});
  }
  assert(S.F.B.size()==7);S.E=S.F;
  if(!S.E.insert(pm(g,b0^b1)))return false;
  H.clear();Q.clear();
  auto push=[&](p2 p,p2 q,int bit){
   if(p[0]==q[0]||p[1]==q[1])return;
   U a=p[0]^q[0],b=p[1]^q[1],c=pm(a,b);
   U z=pm(p[0],q[1])^(bit?pm(g,b1):0);
   U unused=0;if(S.F.coord(c,unused))return;
   auto E=S.E;if(!E.insert(c)||!E.insert(z))return;
   H.push_back({p,q,z,{a,b,c}});
  };
  for(auto p:PP)for(auto q:I)push(p,q,0);
  for(auto q:O){push({g,b0},q,1);push({g,b2},q,1);}
  if(H.size()<8)return false;
  if(none_of(H.begin(),H.end(),[&](const auto&f){return f.p[0]==g&&(f.p[1]==b0||f.p[1]==b2);}))return false;
  auto E=S.E;for(auto h:H)E.insert(h.z);
  if(E.B.size()<16)return false;
  L[0]=R;++passes;
  return dfs(0,S);
 }
 bool launch_outside(){
  ++settings;Physical K;
  for(auto t:L[1])K.insert(t.x);
  if(!K.insert(pm(g,b0^b2)))return false;
  auto F=K;if(!F.insert(pm(g,b0^b1)))return false;
  bool good=false;
  for(U b:{b0,b2})for(auto [u,v]:O)if(u!=g&&v!=b){
   U C=pm(g^u,b^v),Z=pm(g,v^b1),r=0;
   if(K.coord(C,r))continue;
   auto E=F;E.insert(C);if(E.insert(Z))good=true;
  }
  if(!good)return false;
  ++local;U B2=span(vector<U>{b0,b2});
  for(U z=1;z<32;z++)if((BR>>z&1)&&(pair<U,U>{shift(b0,BR,z),shift(b2,BR,z)}<pair<U,U>{b0,b2}))return false;
  ++pnorm;
  vector<p2>A,B;
  for(U a=1;a<16;a++)if(a!=g)for(U c=a+1;c<16;c++)if(c!=g&&(a^c)!=g){
   if((AR>>a&1)&&(AR>>c&1))continue;
   bool ok=true;
   for(U z=1;z<16;z++)if(AR>>z&1){
    U a1=shift(a,AR,z),c1=shift(c,AR,z);
    if(pair<U,U>{min(a1,c1),max(a1,c1)}<pair<U,U>{a,c}){ok=false;break;}
   }
   if(ok)A.push_back({a,c});
  }
  for(U b=1;b<32;b++)if(!(B2>>b&1)){
   U B3=B2|(B2<<0);B3=B2;for(U y=B2;y;y&=y-1)B3|=1u<<(low(y)^b);
   for(U c=1;c<32;c++)if(!(B3>>c&1)&&(!((BR>>b0&1)&&(BR>>b2&1)&&(BR>>b&1)&&(BR>>c&1)))){
    bool ok=true;
    for(U z=1;z<32;z++)if((BR>>z&1)&&shift(b0,BR,z)==b0&&shift(b2,BR,z)==b2){
     if(pair<U,U>{shift(b,BR,z),shift(c,BR,z)}<pair<U,U>{b,c}){ok=false;break;}
    }
    if(ok)B.push_back({b,c});
   }
  }
  aopts+=A.size();bopts+=B.size();
  for(auto [a,c]:A)for(auto [b,e]:B)if(chart({a,b},{c,e}))return true;
  return false;
 }
 bool solve(int da,int db){
  assert(da==3&&db==4);L[1].clear();
  Physical L1;
  for(auto [a,b]:I)if(L1.insert(pm(a,b)))L[1].push_back({a,b,pm(a,b)});
  assert(L1.B.size()==4);
  vector<U>A,B;
  for(auto [a,b]:I){A.push_back(a);B.push_back(b);}
  for(auto [a,b]:O){A.push_back(a);B.push_back(b);}
  AR=span(A);BR=span(B);assert(__builtin_popcount(AR)==8&&__builtin_popcount(BR)==16);
  for(auto [g0,bv]:O)for(auto [u0,d0]:O)if(g0!=u0){
   g=g0;b1=bv;u=u0;d=d0;
   if(d!=b1){b0=d;for(b2=1;b2<32;b2++)if(b2!=b0&&launch_outside())return true;}
   b2=d;for(b0=1;b0<32;b0++)if(b0!=b1&&b0!=b2&&launch_outside())return true;
  }
  return false;
 }
};
int main(int argc,char**argv){
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 int id,da,db,s,ni,no,h=0,lo=atoi(argv[1]),hi=atoi(argv[2]);Solve350 X;
 while(cin>>id>>da>>db>>s>>ni>>no){
  X.I.resize(ni);X.O.resize(no);
  for(auto &t:X.I)cin>>t[0]>>t[1];for(auto&t:X.O)cin>>t[0]>>t[1];
  if(da!=3||db!=4)continue;int i=h++;if(i<lo||i>=hi)continue;
  if(X.solve(da,db)){
   cout<<"SUCCESS chart "<<i<<" id "<<id<<" sign "<<s<<" rank "<<X.out.size()<<endl;
   for(auto t:X.out)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
  }
  cout<<"progress "<<i<<" id "<<id<<" sign "<<s<<" settings "<<X.settings<<" local "<<X.local<<" pnorm "<<X.pnorm<<" charts "<<X.charts<<" prepass "<<X.passes<<" dfs "<<X.nodes<<" leaves "<<X.leaves<<endl;
 }
 cout<<"SUMMARY range "<<lo<<' '<<hi<<" h "<<h<<" settings "<<X.settings<<" local "<<X.local<<" pnorm "<<X.pnorm<<" charts "<<X.charts<<" prepass "<<X.passes<<" dfs "<<X.nodes<<" leaves "<<X.leaves<<" Aopts "<<X.aopts<<" Bopts "<<X.bopts<<endl;
}
