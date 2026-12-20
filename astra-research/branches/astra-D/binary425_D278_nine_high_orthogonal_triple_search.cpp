#define D271_LIBRARY
#include "binary425_D271_high_slot_reassignment_search.cpp"
using std::vector;
bool build32(const array<vector<LPair>,3>&Q,LPair ghost,const vector<Rect>&high,Alg &O){
 vector<array<U,2>>AB;
 U P[3]{3,5,1};
 auto push=[&](U a,U b,U W){for(U p=1;p<4;p++)for(U q=1;q<4;q++){
    U z=(p&1?q:0)^((p&2?q:0)<<2);if(z==W)AB.push_back({LA(a,p),LB(b,q)});
 }};
 for(int h=0;h<3;h++){
   Physical L;
   for(auto [a,b,x]:Q[h])if(L.insert(x))for(U W:{P[h],P[h]^9u})push(a,b,W);
 }
 for(U W:{2u,4u,15u})push(ghost.a,ghost.b,W);
 for(auto [a,b,u,v,x,z]:high)AB.push_back({LA(a,1)^LA(u,2),LB(v,1)^LB(b,2)});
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
uint64_t tests278=0,passed278=0,sections=0,lifts=0,dupes=0;
array<map<int,uint64_t>,4> hists;
bool probe(const vector<Rect>&H,Alg&O){
 for(auto y:universe){
   ++tests278;
   U anchor=1u<<(31-__builtin_clz(y.x));auto proj=[&](U x){return x&anchor?x^y.x:x;};
   array<Physical,3>K;
   array<vector<U>,3>B0;
   Physical L;L.insert(y.x);int n=0;bool ok=true;
   for(int c=0;c<3;c++){
     for(auto h:H){U z=proj(h.x[c]);if(K[c].insert(z)){
       B0[c].push_back(z);
       if(!L.insert(z)){ok=false;break;}++n;
     }}
     if(!ok||n>10)break;
   }
   if(!ok||n>10)continue;
   for(auto h:H)if(!L.insert(h.z)){ok=false;break;}
   if(!ok)continue;
   assert(L.B.size()==n+10);
   ++passed278;hists[0][n]++;
   // The section has one sign bit per compact color basis vector.
   int off[3]{0,int(B0[0].size()),int(B0[0].size()+B0[1].size())};
   vector<pair<U,int>>eq;
   for(auto h:H){
     int rhs=0;U m=0;
     for(int c=0;c<3;c++){
       U z=0;assert(K[c].coord(proj(h.x[c]),z));m|=z<<off[c];rhs^=bool(h.x[c]&anchor);
     }
     eq.emplace_back(m,rhs);
   }
   for(U S=0;S<(1u<<n);S++){
     bool ok=true;for(auto [m,r]:eq)if(__builtin_parity(S&m)!=r){ok=false;break;}
     if(!ok)continue;
     ++sections;
     array<vector<LPair>,3>Q;array<Physical,3>E;
     for(int c=0;c<3;c++){
       for(auto t:universe){
         U z=0;if(!K[c].coord(proj(t.x),z))continue;
         if(bool(t.x&anchor)!=__builtin_parity(S&(z<<off[c])))continue;
         if(E[c].insert(t.x))Q[c].push_back(t);
       }
       if(E[c].B.size()!=B0[c].size()){ok=false;break;}
     }
     if(!ok)continue;
     ++lifts;
     // Add arbitrary physical rank-one directions outside the combined
     // existing color, common ghost, and high quotient directions.
     for(auto t:universe)if(L.B.size()<20&&L.insert(t.x))Q[0].push_back(t);
     assert(L.B.size()==20);
     return build32(Q,y,H,O);
   }
 }
 return false;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,scope=0,lim=stoi(argv[1]);string l;
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 set<vector<U>> seen;
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   n++;vector<Rect> H;for(auto t:T){
      auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);
      if(a&&u&&a!=u&&v&&b&&v!=b)H.push_back({a,b,u,v,{pm(a,b),pm(u,v),pm(a^u,b^v)},pm(a,v)});
   }
   if(H.size()<9)continue;
   assert(replay(T));
   for(U t=0;t<(1u<<H.size());t++)if(__builtin_popcount(t)==9){
     vector<U>K;vector<Rect>A;
     for(U u=t;u;u&=u-1){auto z=H[low(u)];K.push_back(sig(z));A.push_back(z);}
     sort(K.begin(),K.end());if(!seen.insert(K).second){++dupes;continue;}
     if(++scope>lim)goto END;
     Alg O;
     if(probe(A,O)){
       cout<<"SUCCESS seed "<<n-1<<" rank "<<O.size()<<endl;
       for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
     }
   }
 }
 END:
 cout<<"SUMMARY inputs "<<n<<" high-nine charts "<<scope<<" duplicates "<<dupes<<" tested ghosts "<<tests278<<" passed278 "<<passed278<<" sections "<<sections<<" lifts "<<lifts<<endl;
 for(auto [k,v]:hists[0])cout<<"projected palette rank "<<k<<' '<<v<<'\n';
}
