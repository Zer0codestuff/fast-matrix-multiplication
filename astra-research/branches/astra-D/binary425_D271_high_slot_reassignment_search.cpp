#define D270_LIBRARY
#include "binary425_D270_rank33_color_hyperplane_rank32.cpp"
struct Search {
 array<Physical,3>L;Physical E;vector<Rect>hi;int d=0;
 bool push(Rect x){
   for(int h=0;h<3;h++)if(L[h].insert(x.x[h])){
     d++;if(d>12||!E.insert(x.x[h]))return false;
   }
   if(!E.insert(x.z))return false;
   hi.push_back(x);return true;
 }
};
U sig(Rect a){return a.a|(a.b<<4)|(a.u<<9)|(a.v<<13);}
Rect unsig(U s){
 U a=s&15,b=(s>>4)&31,u=(s>>9)&15,v=s>>13;
 return {a,b,u,v,{pm(a,b),pm(u,v),pm(a^u,b^v)},pm(a,v)};
}
Rect make_rect(int i,LPair x,int j,LPair y){
 array<LPair,3>R{};R[i]=x;R[j]=y;R[3-i-j]={x.a^y.a,x.b^y.b,pm(x.a^y.a,x.b^y.b)};
 return {R[0].a,R[0].b,R[1].a,R[1].b,{R[0].x,R[1].x,R[2].x},pm(R[0].a,R[1].b)};
}
bool build_search(Search S,Alg&O){
 array<vector<LPair>,3>Q;
 for(int h=0;h<3;h++)for(auto t:universe){U z=0;if(S.L[h].coord(t.x,z))Q[h].push_back(t);}
 for(auto t:universe)if(S.E.B.size()<20){if(S.E.insert(t.x))Q[0].push_back(t);}
 assert(S.E.B.size()==20&&S.hi.size()==8);
 return build(Q,S.hi,O);
}
map<array<int,3>,uint64_t> cases,amb;
uint64_t candidates0=0,passed=0,tries0=0,duplicates0=0;
bool search(Search&S,U after,Alg&O){
 int capacity=12-S.d;assert(capacity>=0&&int(S.hi.size())<=8);
 if(S.hi.size()==8)return build_search(S,O);
 array<vector<LPair>,3>R;
 for(int h=0;h<3;h++)for(auto x:universe){U z=0;if(S.L[h].coord(x.x,z))R[h].push_back(x);}
 vector<U>C;bool flags[1u<<18]{};
 auto queue=[&](Rect q){
   U u=sig(q);if(u<=after||flags[u])return;flags[u]=true;
   int t=0;for(int h=0;h<3;h++){U zz=0;t+=!S.L[h].coord(q.x[h],zz);}
   if(t>capacity)return;
   C.push_back(u);
 };
 if(capacity==0||capacity==1){
   for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)
    for(auto x:R[i])for(auto y:R[j])if(x.a!=y.a&&x.b!=y.b)queue(make_rect(i,x,j,y));
 }else if(capacity==2){
   for(int i=0;i<3;i++){
     int j=(i+1)%3;
     for(auto x:R[i])for(auto y:universe)if(x.a!=y.a&&x.b!=y.b)queue(make_rect(i,x,j,y));
   }
 }else{
   for(auto x:universe)for(auto y:universe)if(x.a!=y.a&&x.b!=y.b)queue(make_rect(0,x,1,y));
 }
 cases[{int(S.hi.size()),S.d,int(C.size())}]++;
 candidates0+=C.size();
 for(U u:C){
   Search V=S;
   if(!V.push(unsig(u)))continue;
   ++passed;
   if(search(V,u,O))return true;
 }
 return false;
}
#ifndef D271_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,scope=0,lim=stoi(argv[1]),drop=stoi(argv[2]),mode=stoi(argv[3]);assert(drop==0||drop==1||drop==2);
 string l;for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 set<vector<U>> seen;
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   n++;int hi=0;
   for(auto t:T){auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);hi+=(a&&u&&a!=u)+(v&&b&&v!=b);}
   if(mode==0&&hi!=14)continue;
   if(mode==1&&hi!=16)continue;
   vector<Rect> high;
   for(auto t:T){
      auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);
      if(a&&u&&a!=u&&v&&b&&v!=b)high.push_back({a,b,u,v,{pm(a,b),pm(u,v),pm(a^u,b^v)},pm(a,v)});
   }
   if(high.size()!=7)continue;
   assert(replay(T));++scope;
   for(int a=-1;a<7;a++){
    if((a==-1)!=(drop==0))continue;
    for(int b=-1;b<7;b++){
     if((b==-1)!=(drop<=1)||b!=-1&&b<=a)continue;
     vector<U> key;
     for(int t=0;t<7;t++)if(t!=a&&t!=b)key.push_back(sig(high[t]));
     sort(key.begin(),key.end());
     if(!seen.insert(key).second){++duplicates0;continue;}
     Search S;bool ok=true;
     for(U t:key)if(!S.push(unsig(t))){ok=false;break;}
     if(!ok)continue;
     ++tries0;
     if(tries0>lim)goto DONE;
     Alg O;
     if(search(S,0,O)){
       cout<<"SUCCESS seed "<<n-1<<" rank "<<O.size()<<" old "<<key.size()<<endl;
       for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
     }
     if(tries0%1000==0)cout<<"progress tries "<<tries0<<" scope "<<scope<<" candidates "<<candidates0<<" passed "<<passed<<" dupe "<<duplicates0<<endl;
    }
   }
 }
 DONE:
 cout<<"SUMMARY inputs "<<n<<" scope "<<scope<<" tries "<<tries0<<" candidates "<<candidates0<<" passed "<<passed<<" dupe "<<duplicates0<<" seen "<<seen.size()<<endl;
 for(auto [k,v]:cases)cout<<"case "<<k[0]<<' '<<k[1]<<' '<<k[2]<<' '<<v<<'\n';
}

#endif
