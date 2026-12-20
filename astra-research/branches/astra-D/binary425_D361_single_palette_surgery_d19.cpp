#define D359_LIBRARY
#include "binary425_D359_d19_triangle_from_rank33_palettes.cpp"
using std::vector;
using std::array;
using TS=array<Physical,3>;
using Key=array<array<U,20>,3>;
Key key(const TS&T){
 Key R{};
 for(int h=0;h<3;h++)for(int k=0;k<20;k++)if(T[h].E[k]){
  U w=T[h].E[k];for(int j=k-1;j>=0;j--)if(w>>j&1)w^=R[h][j];R[h][k]=w;
 }
 return R;
}
bool mixed_relax(const TS&S){
 array<vector<LPair>,3>B;
 for(int h=0;h<3;h++){
  Physical K;
  for(auto t:universe){U z=0;if(S[h].coord(t.x,z)){B[h].push_back(t);K.insert(t.x);}}
  if(K.B.size()!=S[h].B.size())return false;
 }
 int d=0;
 for(int h=0;h<3;h++){
  auto [i,j]=others(h);bool A=false,C=false;
  for(auto u:B[i])for(auto v:B[j]){
   A|=u.a==v.a&&u.b!=v.b;
   C|=u.b==v.b&&u.a!=v.a;
  }
  if(!A&&!C)return false;
  d+=A&&C;
 }
 return d>=2;
}
struct Search{
 set<Key>seen;
 set<pair<Key,array<U,3>>>fixed;
 uint64_t base=0,charts=0,screened=0,kernels=0,retained=0,highcheck=0;
 Solve359 G;
 int start,cap;
 bool run(const TS&T,const vector<Rect>&H,Alg&O){
  Key Sig=key(T);
  if(seen.insert(Sig).second)base++;
  for(int h=0;h<3;h++){
   set<U> tested;
   for(int drop=-1;drop<7;drop++){
    vector<U>V,Z;
    for(int i=0;i<7;i++)if(i!=drop){U w=0;assert(T[h].coord(H[i].x[h],w));V.push_back(w);Z.push_back(H[i].z);}
    int r=T[h].B.size();
    for(U f=1;f<(1u<<r);f++){
     if(any_of(V.begin(),V.end(),[&](U x){return __builtin_parity(f&x);}))continue;
     if(!tested.insert(f).second)continue;
     array<U,3> Q0{};Q0[h]=f;
     if(!fixed.insert({Sig,Q0}).second)continue;
     ++kernels;
     Physical K,U0,E0;
     // Enumerate the actual physical vectors of T[h] through its echelon pivots,
     // then test the exact stored coordinates under f.
     vector<U>P{0};for(U z:T[h].E)if(z){size_t n=P.size();for(size_t i=0;i<n;i++)P.push_back(P[i]^z);}
     for(U z:P)if(z){U w=0;assert(T[h].coord(z,w));if(!__builtin_parity(f&w))K.insert(z);}
     assert(K.B.size()+1==T[h].B.size());
     for(int i=0;i<3;i++)for(U x:(i==h?K:T[i]).B)U0.insert(x);
     assert(U0.B.size()==12);E0=U0;
     for(U z:Z)assert(E0.insert(z));
     set<U> rems;uint64_t ix=0;
     for(auto t:universe){
      auto S=K;U rr=K.rem(t.x);
      if(!rr||!rems.insert(rr).second||!S.insert(t.x))continue;
      auto E1=E0;if(!E1.insert(t.x))continue;++retained;
      TS X=T;X[h]=S;
      Key Y=key(X);
      if(!seen.insert(Y).second)continue;
      ++charts;
      if(int(charts)>start+cap)return false;
      if(int(charts)<=start)continue;
      if(!mixed_relax(X))continue;
      ++screened;
      if(G.probe(X,O)){cout<<"SUCCESS altered palette "<<h<<" drop "<<drop<<" sign "<<f<<" replacement "<<t.a<<' '<<t.b<<endl;return true;}
     }
    }
   }
  }
  return false;
 }
};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,scope=0;string l;Search S;
 S.start=stoi(argv[1]);S.cap=stoi(argv[2]);
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   n++;int hi=0;
   for(auto t:T){auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);hi+=(a&&u&&a!=u)+(v&&b&&v!=b);}
   if(hi!=14)continue;
   assert(replay(T));++scope;
   TS L;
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
   Alg O;
   if(S.run(L,high,O)){
     cout<<"SUCCESS seed "<<n-1<<" rank "<<O.size()<<endl;
     for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
   }
   if((int)S.charts>S.start+S.cap)break;
   if(scope%200==0)cout<<"progress "<<scope<<" charts "<<S.charts<<" mixed-screen "<<S.screened<<" signs "<<S.G.signs<<" pass "<<S.G.pass<<endl;
 }
 cout<<"SUMMARY inputs "<<n<<" scope "<<scope<<" kernels "<<S.kernels<<" rank-compatible reassignments "<<S.retained<<" unique charts "<<S.charts<<" mixed screen "<<S.screened<<" signs "<<S.G.signs<<" pass "<<S.G.pass<<" start "<<S.start<<" cap "<<S.cap<<endl;
 for(auto [k,v]:S.G.hist)cout<<"even high rank "<<k<<" count "<<v<<endl;
}
