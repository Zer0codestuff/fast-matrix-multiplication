#define D282_LIBRARY
#include "binary425_D282_two_mixed_seed_completion_search.cpp"
using Lane=array<U,3>;
struct State{
 array<Physical,3>K;
 Physical F;
 int d=0;
 bool push(Lane t){
  for(int c=0;c<3;c++)if(K[c].insert(t[c])){
   if(++d>10||!F.insert(t[c]))return false;
  }
  return true;
 }
};
Lane operator^(const Lane&a,const Lane&b){return {a[0]^b[0],a[1]^b[1],a[2]^b[2]};}
int type(const ABslot&s){
 auto[a,u]=PA(s.a);assert(a&&u);return a==u;
}
bool oneA(const ABslot&s){
 auto[a,u]=PA(s.a);return !a||!u||a==u;
}
int miss(const ABslot&s){
 int c=-1;for(int i=0;i<3;i++)if(!s.x[i]){assert(c==-1);c=i;}assert(c>=0);return c;
}
uint64_t nodes=0,leaf=0,unresolved=0,completions=0,chartok=0;
map<int,uint64_t>hist;
bool positive(const State&s,const vector<ABslot>&H,Alg&O){
 ++leaf;++hist[s.d];
 array<vector<LPair>,3>B;
 for(int c=0;c<3;c++){
  Physical T;
  for(auto t:universe){U z=0;if(s.K[c].coord(t.x,z)&&T.insert(t.x))B[c].push_back(t);}
  if(T.B.size()!=s.K[c].B.size()){
   if(s.d<10){
    ++unresolved;
    if(unresolved<=12){
     cout<<"NEEDS_AUGMENTATION rank "<<s.d<<" H";for(auto h:H)cout<<' '<<h.a<<':'<<h.b;cout<<endl;
    }
   }
   return false;
  }
 }
 auto F=s.F;
 for(auto t:universe)if(F.B.size()<20&&F.insert(t.x))B[0].push_back(t);
 assert(F.B.size()==20);
 ++completions;return build32(B,H,O);
}
bool dfs(const State&s,const vector<ABslot>&H,const array<ABslot,4>&R,int i,Alg&O){
 ++nodes;
 if(i==7)return positive(s,H,O);
 for(auto V:R){
  auto T=s;
  if(T.push(H[i].x^V.x)&&T.F.insert(H[i].z^V.z)&&dfs(T,H,R,i+1,O))return true;
 }
 return false;
}
bool chart(const vector<ABslot>&H,Alg&O){
 assert(H.size()==12);array<vector<int>,3>M;
 for(int i=7;i<12;i++)M[miss(H[i])].push_back(i);
 if(any_of(M.begin(),M.end(),[](auto v){return v.empty()||v.size()>2;}))return false;
 for(auto m:M)if(m.size()==2&&oneA(H[m[0]])==oneA(H[m[1]]))return false;
 State s;vector<U>X;
 for(auto m:M)if(m.size()==2){
  if(!s.push(H[m[0]].x^H[m[1]].x))return false;
  X.push_back(H[m[0]].z^H[m[1]].z);
 }
 auto P=H[M[0][0]],Q=H[M[1][0]],R=H[M[2][0]];
 if(!s.push(P.x^Q.x^R.x))return false;
 X.push_back(P.z^Q.z^R.z);
 for(U v:X)if(!s.F.insert(v))return false;
 ++chartok;
 return dfs(s,H,{{{0,0,{0,0,0},0},P,Q,{0,0,P.x^Q.x,P.z^Q.z}}},0,O);
}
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
   if(H.size()<7||M.size()<5)continue;
   assert(replay(T));
   for(U t=0;t<(1u<<H.size());t++)if(__builtin_popcount(t)==7)
    for(U q=0;q<(1u<<M.size());q++)if(__builtin_popcount(q)==5){
     vector<ABslot>A;vector<U>K;
     for(U u=t;u;u&=u-1){auto z=H[low(u)];K.push_back(z.a|(z.b<<8));A.push_back(z);}
     for(U u=q;u;u&=u-1){auto z=M[low(u)];K.push_back(z.a|(z.b<<8));A.push_back(z);}
     sort(K.begin(),K.begin()+7);sort(K.begin()+7,K.end());
     if(!seen.insert(K).second){++dupe;continue;}
     if(++scope>lim)goto END;
     Alg O;
     if(chart(A,O)){
       cout<<"SUCCESS seed "<<n-1<<" rank "<<O.size()<<endl;
       for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
     }
   }
 }
 END:
 cout<<"SUMMARY inputs "<<n<<" charts "<<scope<<" duplicates "<<dupe<<" start "<<chartok<<" nodes "<<nodes<<" leaves "<<leaf<<" unresolved "<<unresolved<<" lifts "<<completions<<endl;
 for(auto [k,v]:hist)cout<<"leaf rank "<<k<<" count "<<v<<'\n';
}
