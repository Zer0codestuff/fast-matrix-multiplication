#define D271_LIBRARY
#include "binary425_D271_high_slot_reassignment_search.cpp"
using std::vector;
int maxr=32,kh=9;
struct Search1 {
 array<Physical,3>L;Physical P,E;vector<Rect>hi;int d=0;
 bool push(Rect x){
   for(int h=0;h<3;h++)if(L[h].insert(x.x[h])){
     d++;if(d>maxr-20)return false;
     if(P.insert(x.x[h])&&!E.insert(x.x[h]))return false;
     if(int(P.B.size())>20-kh||d-int(P.B.size())>maxr-40+kh)return false;
   }
   if(!E.insert(x.z))return false;
   hi.push_back(x);return true;
 }
};
bool witness(Search1 S,Alg&O){
 const int dim=20-kh,D=maxr-20;
 array<vector<LPair>,3> palette;
 for(int h=0;h<3;h++){
   Physical B;
   for(auto t:universe){U z=0;if(S.L[h].coord(t.x,z)&&B.insert(t.x))palette[h].push_back(t);}
   assert(B.B.size()==S.L[h].B.size());
 }
 for(auto x:universe)if(int(S.P.B.size())<dim && S.E.insert(x.x)){
   assert(S.P.insert(x.x)&&S.L[0].insert(x.x));palette[0].push_back(x);++S.d;
 }
 assert(int(S.P.B.size())==dim&&S.E.B.size()==20&&S.d<=D);
 for(auto x:universe)if(S.d<D){
   U z=0;if(!S.P.coord(x.x,z))continue;
   for(int h=0;h<3&&S.d<D;h++)if(S.L[h].insert(x.x)){palette[h].push_back(x);++S.d;}
 }
 assert(S.d==D);
 vector<array<U,2>>AB;
 U P0[3]{3,5,1};
 Physical base;
 for(int h=0;h<3;h++)for(auto [a,b,x]:palette[h]){
   U P=P0[h];bool newdir=base.insert(x);
   for(U M:{P,P^9u})if(M==P||newdir)
     for(U i=1;i<4;i++)for(U j=1;j<4;j++)if(((i&1?j:0)^((i&2?j:0)<<2))==M)AB.push_back({LA(a,i),LB(b,j)});
 }
 assert(int(base.B.size())==dim);
 for(auto [a,b,u,v,x,z]:S.hi)AB.push_back({LA(a,1)^LA(u,2),LB(v,1)^LB(b,2)});
 assert(int(AB.size())==maxr);
 E EV;for(int k=0;k<maxr;k++)EV.add(dy(AB[k][0],AB[k][1],10),1ull<<k);
 assert(int(EV.Q.size())==maxr);
 O.resize(maxr);for(int k=0;k<maxr;k++){O[k][0]=AB[k][0];O[k][1]=AB[k][1];}
 for(int a=0;a<4;a++)for(int b=0;b<5;b++){
   V Z;for(int k=0;k<2;k++)Z.set((2*a+k)*10+5*k+b);
   B x=0;assert(EV.solve(Z,x));
   for(B u=x;u;u&=u-1)O[low(u)][2]|=1u<<(4*b+a);
 }
 assert(replay(O));return true;
}
bool go1(Search1&S,U after,Alg&O){
 if(int(S.hi.size())==kh)return witness(S,O);
 int cap=maxr-20-S.d;
 // If at most two physical lane directions can be added, these
 // catalogues give complete membership covers, not heuristic pools.
 array<vector<LPair>,3>R;
 for(int h=0;h<3;h++)for(auto x:universe){U z=0;if(S.L[h].coord(x.x,z))R[h].push_back(x);}
 vector<U>C;bool flags[1u<<18]{};
 auto queue=[&](Rect q){
   U u=sig(q);if(u<=after||flags[u])return;flags[u]=true;
   int t=0;for(int h=0;h<3;h++){U zz=0;t+=!S.L[h].coord(q.x[h],zz);}
   if(t>cap)return;
   C.push_back(u);
 };
 if(cap==0||cap==1){
   for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)
    for(auto x:R[i])for(auto y:R[j])if(x.a!=y.a&&x.b!=y.b)queue(make_rect(i,x,j,y));
 }else if(cap==2){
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
   Search1 V=S;
   if(!V.push(unsig(u)))continue;
   ++passed;
   if(go1(V,u,O))return true;
 }
 return false;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,scope=0,lim=stoi(argv[1]),keep=stoi(argv[2]),mode=stoi(argv[3]);kh=stoi(argv[4]);maxr=stoi(argv[5]);assert(kh>=7&&kh<=12&&(maxr==32||maxr==33)&&keep<=kh);
 string l;for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 set<vector<U>> seen;map<pair<int,int>,uint64_t> shapes;
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   n++;int hi=0;
   for(auto t:T){auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);hi+=(a&&u&&a!=u)+(v&&b&&v!=b);}
   if(mode>=0&&hi!=mode)continue;
   vector<Rect> high;
   for(auto t:T){
      auto [a,u]=PA(t[0]);auto [v,b]=PB(t[1]);
      if(a&&u&&a!=u&&v&&b&&v!=b)high.push_back({a,b,u,v,{pm(a,b),pm(u,v),pm(a^u,b^v)},pm(a,v)});
   }
   if(int(high.size())<keep)continue;
   assert(replay(T));++scope;
   for(U z=0;z<(1u<<high.size());z++)if(__builtin_popcount(z)==keep){
     vector<U> key;for(U u=z;u;u&=u-1)key.push_back(sig(high[low(u)]));
     sort(key.begin(),key.end());
     if(!seen.insert(key).second){++duplicates0;continue;}
     Search1 S;bool ok=true;
     for(U t:key)if(!S.push(unsig(t))){ok=false;break;}
     if(!ok)continue;
     ++tries0;shapes[{S.d,S.P.B.size()}]++;
     if(tries0>lim)goto DONE;
     Alg O;
     if(go1(S,0,O)){
       cout<<"SUCCESS seed "<<n-1<<" rank "<<O.size()<<" old "<<keep<<" high "<<kh<<endl;
       for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
     }
     if(tries0%1000==0)cout<<"progress tries "<<tries0<<" scope "<<scope<<" candidates "<<candidates0<<" passed "<<passed<<" dupe "<<duplicates0<<endl;
   }
 }
 DONE:
 cout<<"SUMMARY inputs "<<n<<" scope "<<scope<<" tries "<<tries0<<" candidates "<<candidates0<<" passed "<<passed<<" dupe "<<duplicates0<<" seen "<<seen.size()<<endl;
 for(auto [k,v]:shapes)cout<<"old shape "<<k.first<<' '<<k.second<<' '<<v<<'\n';
 for(auto [k,v]:cases)cout<<"case "<<k[0]<<' '<<k[1]<<' '<<k[2]<<' '<<v<<'\n';
}
