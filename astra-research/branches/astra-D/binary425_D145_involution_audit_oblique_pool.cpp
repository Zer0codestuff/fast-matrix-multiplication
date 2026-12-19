#define main restricted_quot_main_internal
#include "binary425_D134_restricted_flip_lift.cpp"
#undef main
#include <fstream>
#include <map>
#include <string>
#include <sstream>
struct I{
 array<vector<int>,3>v;array<int,3>desc;
 array<vector<int>,3>phys;
};
vector<vector<int>> invol(int n){
 vector<int>v(n);for(int i=0;i<n;i++)v[i]=i;
 vector<vector<int>>V;
 do{bool ok=true;for(int i=0;i<n;i++)if(v[v[i]]!=i){ok=false;break;}if(ok)V.push_back(v);}
 while(next_permutation(v.begin(),v.end()));return V;
}
int moving(vector<int>v){int j=0;for(int i=0;i<int(v.size());i++)j+=v[i]!=i;return j;}
U trans(U b,int m,int n){U r=0;while(b){int q=__builtin_ctz(b);b&=b-1;r|=U(1)<<((q%n)*m+q/n);}return r;}
B key(T t){return B(t[0])+(B(t[1])<<8)+(B(t[2])<<18);}
T apply(T t,const I&J){
 T U0{};for(int j=0;j<3;j++){U a=t[j];while(a){int k=__builtin_ctz(a);a&=a-1;U0[j]|=U(1)<<J.v[j][k];}}
 return U0;
}
int main(int argc,char**argv){
 vector<I>S;
 for(auto P:invol(4))if(moving(P)==4)for(auto Q:invol(2))for(auto R:invol(5)){
  I A;A.desc={moving(P),moving(Q),moving(R)};A.phys={P,Q,R};
  for(int i=0;i<4;i++)for(int j=0;j<2;j++)A.v[0].push_back(P[i]*2+Q[j]);
  for(int i=0;i<2;i++)for(int j=0;j<5;j++)A.v[1].push_back(Q[i]*5+R[j]);
  for(int i=0;i<5;i++)for(int j=0;j<4;j++)A.v[2].push_back(R[i]*4+P[j]);
  S.push_back(A);
 }
 map<array<int,3>,pair<int,int>>Best;
 unordered_set<B>seen;
 int n=0;
 for(int arg=1;arg<argc;arg++){
   ifstream f(argv[arg]);string s;
   while(getline(f,s)){
     if(s.rfind("NEUTRAL ",0)!=0)continue;
     int id,u,v,z,r;string txt;istringstream x(s);x>>txt>>id>>u>>v>>z>>r;assert(r==33);
     Alg A;unordered_set<B>G;
     for(int i=0;i<r;i++){getline(f,s);istringstream x(s);U a,b,c;x>>a>>b>>c;assert(a&&b&&c);
       T t={trans(a,2,4),trans(c,5,2),trans(b,4,5)};A.push_back(t);G.insert(key(t));}
     if(!seen.insert(scheme_hash(A)).second)continue;
     ++n;
     for(size_t j=0;j<S.size();j++){
      const auto &I0=S[j];int p=0,m=0;
      for(T t:A){
        T u=apply(t,I0);if(t<u&&G.count(key(u)))p++;else if(t==u)m++;
      }
      auto cur=make_pair(p,m);
      if(!Best.count(I0.desc)||cur>Best[I0.desc]){
       Best[I0.desc]=cur;
       cout<<"BEST "<<arg<<" "<<n<<" "<<id<<" "<<u<<" "<<v<<" "<<j<<" "<<I0.desc[0]<<" "<<I0.desc[1]<<" "<<I0.desc[2]<<" "<<p<<" "<<m<<endl;
       for(auto z:I0.phys){for(int q:z)cout<<q<<" ";cout<<"\n";}
       for(auto t:A)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
      }
     }
   }
 }
 cerr<<"covariant physical involution states "<<n<<" actions "<<S.size()<<endl;
}
