#define D232_LIBRARY
#include "binary425_D232_all_three_legs_oblique_rank_screen.cpp"
struct Physical {
 array<U,20>E{};array<U,20>C{};vector<U>B;
 bool insert(U x){U z=0;for(;x;){int k=31-__builtin_clz(x);if(E[k]){x^=E[k];z^=C[k];}else{C[k]=z^(1u<<B.size());E[k]=x;B.push_back(x);return true;}}return false;}
 bool coord(U x,U &z)const{for(;x;){int k=31-__builtin_clz(x);if(!E[k])return false;x^=E[k];z^=C[k];}return true;}
 U rem(U x)const{U z=0;for(;x;){int k=31-__builtin_clz(x);if(E[k])x^=E[k];else{x^=1u<<k;z^=1u<<k;}}return z;}
};
U pm(U a,U b){U z=0;for(int i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
U LA(U a,U k){U z=0;for(int i=0;i<4;i++)if(a>>i&1)z|=k<<(2*i);return z;}
U LB(U b,U k){return (k&1?b:0)^((k&2?b:0)<<5);}
array<U,2> PA(U a){U u=0,v=0;for(int i=0;i<4;i++){u|=((a>>(2*i))&1)<<i;v|=((a>>(2*i+1))&1)<<i;}return {u,v};}
array<U,2> PB(U b){return {b&31,b>>5};}
struct Rect {U a,b,u,v;array<U,3>x;U z;};
struct LPair {U a,b,x;};
vector<LPair> universe;
vector<Rect> rectangles(const array<Physical,3>&L,const array<vector<LPair>,3>&R){
 vector<Rect> out;
 for(auto [a,b,x]:R[0])for(auto [u,v,y]:R[1]){
    if(a==u||b==v)continue;
    U z=pm(a^u,b^v),q=0;
    if(L[2].coord(z,q))out.push_back({a,b,u,v,{x,y,z},pm(a,v)});
 }
 return out;
}
bool build(const array<vector<LPair>,3>&Q,const vector<Rect>&high,Alg &O){
 vector<array<U,2>>AB;
 U P[3]{3,5,1};
 for(int h=0;h<3;h++){
   Physical L;
   for(auto [a,b,x]:Q[h])if(L.insert(x)){
      for(U W:{P[h],P[h]^9u})for(U p=1;p<4;p++)for(U q=1;q<4;q++){
        U z=(p&1?q:0)^((p&2?q:0)<<2);
        if(z==W)AB.push_back({LA(a,p),LB(b,q)});
      }
   }
 }
 for(auto [a,b,u,v,x,z]:high)AB.push_back({LA(a,1)^LA(u,2),LB(v,1)^LB(b,2)});
 assert(AB.size()==32);
 E EV;for(int k=0;k<32;k++)EV.add(dy(AB[k][0],AB[k][1],10),1ull<<k);
 assert(EV.Q.size()==32);
 O.resize(32);for(int k=0;k<32;k++){O[k][0]=AB[k][0];O[k][1]=AB[k][1];}
 for(int a=0;a<4;a++)for(int b=0;b<5;b++){
 }
 for(int a=0;a<4;a++)for(int b=0;b<5;b++){
   struct V Z;for(int k=0;k<2;k++)Z.set((2*a+k)*10+5*k+b);
   B x=0;assert(EV.solve(Z,x));
   for(B u=x;u;u&=u-1)O[low(u)][2]|=1u<<(4*b+a);
 }
 assert(replay(O));return true;
}
uint64_t tests=0,rank1fails=0,charts=0;
int peak=0;map<int,uint64_t>scores,rawC;
bool check(const array<Physical,3>&L,Alg&O){
 array<vector<LPair>,3> R;
 for(int h=0;h<3;h++)for(auto t:universe){U z=0;if(L[h].coord(t.x,z))R[h].push_back(t);}
 auto H=rectangles(L,R);++rawC[H.size()];
 for(int h=0;h<3;h++)for(U f=1;f<(1u<<L[h].B.size());f++){
   ++tests;
   array<vector<LPair>,3> Q=R;Q[h].clear();Physical E,M;
   for(auto [a,b,x]:R[h]){U y=0;assert(L[h].coord(x,y));if(!__builtin_parity(f&y)){Q[h].push_back({a,b,x});M.insert(x);}}
   if(M.B.size()+1!=int(L[h].B.size())){++rank1fails;continue;}
   for(int j=0;j<3;j++)if(j==h){for(U x:M.B)E.insert(x);}
   else for(U x:L[j].B)E.insert(x);
   assert(E.B.size()==12);
   vector<Rect> high;
   for(auto t:H){
      U z=0;assert(L[h].coord(t.x[h],z));
      if(!__builtin_parity(f&z)&&E.insert(t.z))high.push_back(t);
      if(high.size()==8)return build(Q,high,O);
   }
   scores[high.size()]++;peak=max(peak,int(high.size()));
 }
 return false;
}
#ifndef D270_LIBRARY
int main(){
 ios::sync_with_stdio(false);int n=0,scope=0;string l;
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
   ++charts;
   Alg O;if(check(L,O)){
      cout<<"SUCCESS seed "<<n-1<<" rank "<<O.size()<<endl;
      for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
   }
   if(charts%500==0)cout<<"progress "<<charts<<" scope "<<scope<<" tests "<<tests<<" peak "<<peak<<endl;
 }
 cout<<"SUMMARY inputs "<<n<<" scope "<<scope<<" charts "<<charts<<" tests "<<tests<<" no-rankone "<<rank1fails<<" peak "<<peak<<endl;
 for(auto [k,v]:scores)cout<<"score "<<k<<' '<<v<<'\n';
 for(auto [k,v]:rawC)cout<<"high options "<<k<<' '<<v<<'\n';
}

#endif
