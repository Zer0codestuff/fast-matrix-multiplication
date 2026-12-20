#define D282_LIBRARY
#include "binary425_D282_two_mixed_seed_completion_search.cpp"
vector<ABslot> allmixed;
int tmask(const ABslot&s){
 auto [a,u]=PA(s.a);auto[v,b]=PB(s.b);
 if(a&&u&&a!=u){assert(!(v&&b&&v!=b));return 4+((!!v)|((!!b)<<1));}
 assert(v&&b&&v!=b);return (!!a)|((!!u)<<1);
}
uint64_t partial=0,pairs=0,passed=0,deficient=0,solved=0;
array<map<int,uint64_t>,4> h;
bool rankone(const array<Physical,3>&K,array<vector<LPair>,3>&Q){
 for(int c=0;c<3;c++){
  Physical T;
  for(auto t:universe){U z=0;if(K[c].coord(t.x,z)&&T.insert(t.x))Q[c].push_back(t);}
  if(T.B.size()!=K[c].B.size())return false;
 }
 return true;
}
bool probe285(const vector<ABslot>&H,Alg&O){
 assert(H.size()==9);const auto&G=H[0];int typ=tmask(G);
 for(U mask=0;mask<256;mask++){
  ++partial;array<Physical,3>K;
  Physical L;array<U,8>Z;int n=0;bool ok=true;
  for(int c=0;c<3;c++){
   for(int i=1;i<9;i++){
    U z=H[i].x[c]^(mask>>(i-1)&1?G.x[c]:0);
    if(K[c].insert(z)){if(!L.insert(z)){ok=false;break;}++n;}
   }
   if(!ok||n>11)break;
  }
  if(!ok||n>11)continue;
  Physical E=L;
  for(int i=1;i<9;i++){
   Z[i-1]=H[i].z^(mask>>(i-1)&1?G.z:0);
   if(!E.insert(Z[i-1])){ok=false;break;}
  }
  if(!ok)continue;
  ++h[0][n];
  array<vector<LPair>,3>basis;
  if(n==11&&!rankone(K,basis))continue;
  ++h[1][n];
  for(auto T:allmixed){
   if(tmask(T)==typ)continue;
   ++pairs;
   auto K2=K;auto E2=E;int n2=n;bool ok2=true;
   for(int c=0;c<3;c++){
    U z=T.x[c]^G.x[c];
    if(K2[c].insert(z)){
     if(++n2>11||!E2.insert(z)){ok2=false;break;}
    }
   }
   if(!ok2||!E2.insert(T.z^G.z))continue;
   ++passed;++h[2][n2];
   auto q= n==11 ? basis:array<vector<LPair>,3>{};
   if(n<11&&!rankone(K2,q)){
    if(n2<11){
      ++deficient;
      if(deficient<=10){
       cout<<"EXTENSION_REQUIRED "<<n2<<' '<<mask<<" anchor "<<G.a<<' '<<G.b<<" second "<<T.a<<' '<<T.b<<" high";
       for(int i=1;i<9;i++)cout<<' '<<H[i].a<<':'<<H[i].b;cout<<endl;
      }
    }
    continue;
   }
   ++solved;
   for(auto t:universe)if(E2.B.size()<20&&E2.insert(t.x))q[0].push_back(t);
   assert(E2.B.size()==20);
   auto HH=H;HH.push_back(T);
   return build32(q,HH,O);
  }
 }
 return false;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,scope=0,lim=stoi(argv[1]);string l;
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 for(U a=1;a<256;a++)for(U b=1;b<1024;b++){
  auto [u,v]=PA(a);auto [p,q]=PB(b);
  int d=(u&&v&&u!=v)+(p&&q&&p!=q);
  if(d==1)allmixed.push_back(slot(a,b));
 }
 assert(allmixed.size()==61380);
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
   if(H.size()<8||M.empty())continue;
   assert(replay(T));
   for(U t=0;t<(1u<<H.size());t++)if(__builtin_popcount(t)==8)
    for(auto g:M){
     vector<ABslot>A{g};
     vector<U>K{g.a|(g.b<<8)};
     for(U u=t;u;u&=u-1){auto z=H[low(u)];K.push_back(z.a|(z.b<<8));A.push_back(z);}
     sort(K.begin()+1,K.end());if(!seen.insert(K).second){++dupe;continue;}
     if(++scope>lim)goto END;
     Alg O;
     if(probe285(A,O)){
       cout<<"SUCCESS seed "<<n-1<<" rank "<<O.size()<<endl;
       for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
     }
   }
 }
 END:
 cout<<"SUMMARY inputs "<<n<<" charts "<<scope<<" duplicates "<<dupe<<" masks "<<partial<<" mixed trials "<<pairs<<" passes "<<passed<<" deficient "<<deficient<<" lifts "<<solved<<endl;
 for(int k=0;k<3;k++)for(auto [d,v]:h[k])cout<<"stage "<<k<<" rank "<<d<<" count "<<v<<'\n';
}
