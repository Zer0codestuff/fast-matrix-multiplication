#define D270_LIBRARY
#include "binary425_D270_rank33_color_hyperplane_rank32.cpp"
struct ABslot {U a,b;array<U,3>x;U z;};
ABslot slot(U a0,U b0){
 auto [a,u]=PA(a0);auto [v,b]=PB(b0);
 return {a0,b0,{pm(a,b),pm(u,v),pm(a^u,v^b)},pm(a,v)};
}
bool build32(const array<vector<LPair>,3>&Q,const vector<ABslot>&H,Alg&O){
 vector<array<U,2>>AB;
 U P[3]{3,5,1};
 auto push=[&](U a,U b,U W){for(U p=1;p<4;p++)for(U q=1;q<4;q++){
    U z=(p&1?q:0)^((p&2?q:0)<<2);if(z==W)AB.push_back({LA(a,p),LB(b,q)});
 }};
 for(int h=0;h<3;h++){
   Physical L;
   for(auto [a,b,x]:Q[h])if(L.insert(x))for(U W:{P[h],P[h]^9u})push(a,b,W);
 }
 for(auto [a,b,x,z]:H)AB.push_back({a,b});
 assert(AB.size()==32);
 E EV;for(int k=0;k<32;k++)EV.add(dy(AB[k][0],AB[k][1],10),1ull<<k);
 assert(EV.Q.size()==32);
 O.resize(32);for(int k=0;k<32;k++){O[k][0]=AB[k][0];O[k][1]=AB[k][1];}
 for(int a=0;a<4;a++)for(int b=0;b<5;b++){
   V Z;for(int k=0;k<2;k++)Z.set((2*a+k)*10+5*k+b);
   B x=0;assert(EV.solve(Z,x));
   for(B u=x;u;u&=u-1)O[low(u)][2]|=1u<<(4*b+a);
 }
 assert(replay(O));return true;
}
uint64_t tests282=0,passed282=0,lifts282=0;
array<map<int,uint64_t>,4> hists282;
bool probe(const vector<ABslot>&H,Alg&O){
 assert(H.size()==10);const auto&G=H[0];
 for(U mask=1;mask<(1u<<9);mask+=2){
   ++tests282;
   array<Physical,3>K;
   Physical L;int n=0;bool ok=true;
   for(int c=0;c<3;c++){
     for(int i=1;i<10;i++){
       U z=H[i].x[c]^(mask>>(i-1)&1?G.x[c]:0);
       if(K[c].insert(z)){if(!L.insert(z)){ok=false;break;}++n;}
     }
     if(!ok||n>11)break;
   }
   if(!ok||n>11)continue;
   for(int i=1;i<10;i++){U z=H[i].z^(mask>>(i-1)&1?G.z:0);if(!L.insert(z)){ok=false;break;}}
   if(!ok)continue;
   assert(L.B.size()==n+9);
   // The anchor must represent a genuinely extra wrong-inner direction;
   // this follows from exact known feasibility, but is safe to require.
   bool extra=false;
   for(int c=0;c<3;c++){U y=0;if(!K[c].coord(G.x[c],y))extra=true;}
   if(!extra)continue;
   ++passed282;hists282[0][n]++;
   array<vector<LPair>,3>Q;array<Physical,3>E;
   for(int c=0;c<3;c++){
     for(auto t:universe){U z=0;if(K[c].coord(t.x,z)&&E[c].insert(t.x))Q[c].push_back(t);}
     if(E[c].B.size()!=K[c].B.size()){ok=false;break;}
   }
   if(!ok)continue;
   ++lifts282;
   for(auto t:universe)if(L.B.size()<20&&L.insert(t.x))Q[0].push_back(t);
   assert(L.B.size()==20);
   return build32(Q,H,O);
 }
 return false;
}
#ifndef D282_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,scope=0,lim=stoi(argv[1]);string l;
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 set<vector<U>> seen;uint64_t dupe=0;
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   n++;vector<ABslot> H,M;for(auto t:T){
      auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);
      int w=(a&&u&&a!=u)+(v&&b&&v!=b);
      if(w==2)H.push_back(slot(t[0],t[1]));
      if(w==1)M.push_back(slot(t[0],t[1]));
   }
   if(H.size()<8||M.size()<2)continue;
   assert(replay(T));
   for(U t=0;t<(1u<<H.size());t++)if(__builtin_popcount(t)==8)
    for(int i=0;i<int(M.size());i++)for(int j=i+1;j<int(M.size());j++){
     vector<ABslot>A{M[i],M[j]};
     vector<U>K{M[i].a|(M[i].b<<8),M[j].a|(M[j].b<<8)};sort(K.begin(),K.end());
     for(U u=t;u;u&=u-1){auto z=H[low(u)];K.push_back(z.a|(z.b<<8));A.push_back(z);}
     sort(K.begin()+2,K.end());if(!seen.insert(K).second){++dupe;continue;}
     if(++scope>lim)goto END;
     Alg O;
     if(probe(A,O)){
       cout<<"SUCCESS seed "<<n-1<<" rank "<<O.size()<<endl;
       for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
     }
   }
 }
 END:
 cout<<"SUMMARY inputs "<<n<<" charts "<<scope<<" duplicates "<<dupe<<" tested masks "<<tests282<<" passed "<<passed282<<" lifts "<<lifts282<<endl;
 for(auto [k,v]:hists282[0])cout<<"projected palette rank "<<k<<' '<<v<<'\n';
}
#endif
