#define D197_LIBRARY
#include "binary425_D197_one_color_partial_bridge_search.cpp"
struct Hash {size_t operator()(const array<B,4>&a)const {B x=0;for(auto u:a)x=mix(x^u);return x;}};
U matvec(B P,U x,int d){
 U z=0,all=(1u<<d)-1;
 for(U u=x;u;u&=u-1)z^=U((P>>(d*low(u)))&all);
 return z;
}
bool idempotent(B P,int d){
 U m=(1u<<d)-1;
 for(int i=0;i<d;i++){U u=(P>>(d*i))&m;if(matvec(P,u,d)!=u)return false;}
 return true;
}
vector<B> all_idempotents(int d) {
 vector<B> P;
 assert(d>=2&&d<=5);
 if(d<=4){
   for(B x=0;x<(1ull<<(d*d));x++)if(idempotent(x,d))P.push_back(x);
   assert(P.size()==(d==2?8:d==3?58:802));return P;
 }
 // Enumerate all ordered complementary image/kernel spaces, one unique projection per pair.
 vector<pair<U,vector<U>>> subs{{1,{}}};set<U> seen{1};
 for(int i=0;i<int(subs.size());i++)for(U s=1;s<(1u<<d);s++){
   const auto [v,C]=subs[i];if((v>>s)&1)continue;
   U u=v;for(U x=v;x;x&=x-1)u|=1u<<(s^low(x));
   if(seen.insert(u).second){auto W=C;W.push_back(s);subs.emplace_back(u,W);}
 }
 for(auto [u,U0]:subs)for(auto [v,V0]:subs){
   if((u&v)!=1||int(U0.size()+V0.size())!=d)continue;
   vector<U> G=U0;G.insert(G.end(),V0.begin(),V0.end());array<U,32>inv{};
   for(U x=0;x<(1u<<d);x++){U y=0;for(U s=x;s;s&=s-1)y^=G[low(s)];inv[y]=x;}
   B a=0;
   for(int j=0;j<d;j++){
      U p=0;for(U s=inv[1u<<j]&((1u<<U0.size())-1);s;s&=s-1)p^=U0[low(s)];
      a|=B(p)<<(j*d);
   }
   assert(idempotent(a,d));P.push_back(a);
 }
 assert(P.size()==20834);return P;
}
B coefficient(Alg&Out,const Alg&A,const vector<int>&I,B P){
 int d=int(I.size());
 vector<U> G;set<U> span{0};int r=0;
 for(int mode=0;mode<2;mode++)for(U i=1;i<(1u<<d);i++){
   U j=matvec(P,i,d);
   if(mode?j!=0:j!=i)continue;
   if(span.count(i))continue;
   vector<U>W(span.begin(),span.end());for(U u:W)span.insert(u^i);
   G.push_back(i);if(!mode)r++;
 }
 assert(int(G.size())==d);
 vector<U> inv(1<<d);
 for(U x=0;x<(1u<<d);x++){
    U z=0;for(U u=x;u;u&=u-1)z^=G[low(u)];inv[z]=x;
 }
 for(int j=0;j<d;j++){
   T t{};t[1]=A[I[j]][1];
   for(U u=G[j];u;u&=u-1)t[0]^=A[I[low(u)]][0];
   for(int i=0;i<d;i++)if((inv[1u<<i]>>j)&1)t[2]^=A[I[i]][2];
   if(j<r)t[1]^=1u<<9;
   Out[I[j]]=t;
 }
 return r;
}
struct Type{V r;B P;};
struct Bucket{vector<int>I;vector<Type>U;};
bool group_lift(const Alg&A,Alg&O,int lim,uint64_t &nodes,bool &capped,int &maxd,int &multi){
 static const vector<vector<B>> stocks{{},{},all_idempotents(2),all_idempotents(3),all_idempotents(4),all_idempotents(5)};
 V Miss;for(int i=0;i<4;i++)Miss.set((2*i+1)*20+16+i);
 E singleton;map<U,vector<int>>G;
 for(int k=0;k<int(A.size());k++)G[A[k][1]].push_back(k);
 for(auto [b,I]:G)if(I.size()==1){int i=I[0];singleton.add(dy(A[i][0],A[i][2],20),1ull<<i);}
 vector<Bucket> T;
 for(auto [b,I]:G)if(I.size()>=2){
   int d=I.size();maxd=max(maxd,d);
   if(d>5){capped=true;return false;}
   vector<V>L;for(int j=0;j<d;j++)for(int i=0;i<d;i++)L.push_back(singleton.rem(dy(A[I[i]][0],A[I[j]][2],20)));
   Bucket Z;Z.I=I;
   unordered_set<array<B,4>,Hash>seen;
   for(B p:stocks[d]){
      V u;for(B s=p;s;s&=s-1)u.add(L[low(s)]);
      if(seen.insert(u.a).second)Z.U.push_back({u,p});
   }
   T.push_back(Z);
 }
 multi=T.size();
 sort(T.begin(),T.end(),[](auto&a,auto&b){return a.U.size()<b.U.size();});
 vector<E> suffix(T.size()+1);
 for(int j=int(T.size())-1;j>=0;j--){suffix[j]=suffix[j+1];for(auto q:T[j].U)suffix[j].add(q.r);}
 V need=singleton.rem(Miss);
 B unused=0;if(!suffix[0].solve(need,unused))return false;
 vector<unordered_map<array<B,4>,vector<int>,Hash>> keys(T.size());
 for(int j=0;j<int(T.size());j++)for(int i=0;i<int(T[j].U.size());i++)keys[j][suffix[j+1].rem(T[j].U[i].r).a].push_back(i);
 vector<unordered_set<array<B,4>,Hash>> fail(T.size()+1);vector<int>choice(T.size());
 auto choose=[&](auto&&self,int s,V need)->bool{
     if(++nodes>lim){capped=true;return false;}
     if(s==int(T.size()))return need.hi()<0;
     if(fail[s].contains(need.a))return false;
     auto p=keys[s].find(suffix[s+1].rem(need).a);
     if(p!=keys[s].end())for(int i:p->second){
        choice[s]=i;
        if(self(self,s+1,need^T[s].U[i].r))return true;
        if(capped)return false;
     }
     fail[s].insert(need.a);return false;
 };
 if(!choose(choose,0,need))return false;
 O=A;
 for(int j=0;j<int(T.size());j++)coefficient(O,A,T[j].I,T[j].U[choice[j]].P);
 V Rem=Miss;
 for(auto t:O)if((t[1]>>9)&1)Rem.add(dy(t[0],t[2],20));
 B s=0;assert(singleton.solve(Rem,s));
 for(B u=s;u;u&=u-1)O[low(u)][1]^=1u<<9;
 assert(replay(O));tidy(O);return true;
}
#ifndef D198_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,s=0,lo=stoi(argv[1]),hi=stoi(argv[2]),lim=stoi(argv[3]);
 string l;uint64_t nodes=0;int caps=0,maxd=0,maxg=0;
 while(getline(cin,l)){
   if(!l.starts_with("PARTIAL "))continue;
   istringstream L0(l);string q;int seed,v,c,r;L0>>q>>seed>>v>>c>>r;assert(r==32);
   Alg T(32);for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   int i=s++;if(i<lo)continue;if(i>=hi)break;
   assert(exact_partial(T));
   Alg O;int d=0,g=0;uint64_t z=0;bool cap=false;
   ++n;
   if(group_lift(T,O,lim,z,cap,d,g)){
     cout<<"SUCCESS "<<i<<' '<<seed<<' '<<v<<' '<<c<<" rank "<<O.size()<<endl;
     for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
     return 0;
   }
   caps+=cap;maxd=max(maxd,d);maxg=max(maxg,g);nodes+=z;
   if(n%100==0)cout<<"progress "<<i<<" caps "<<caps<<" nodes "<<nodes<<" max_block "<<maxd<<" groups "<<maxg<<endl;
 }
 cout<<"SUMMARY "<<n<<" caps "<<caps<<" nodes "<<nodes<<" max_block "<<maxd<<" groups "<<maxg<<endl;
}
#endif
