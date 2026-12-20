#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
using T=array<U,3>;
struct Span{
 array<U,20>E{};int n=0;
 bool add(U x){for(;x;){int k=31-__builtin_clz(x);if(E[k])x^=E[k];else{E[k]=x;n++;return true;}}return false;}
 U rem(U x)const{U z=0;for(;x;){int k=31-__builtin_clz(x);if(E[k])x^=E[k];else{z^=1u<<k;x^=1u<<k;}}return z;}
};
U d(U a,U b){U z=0;for(int i=0;i<4;i++)if(a>>i&1)z|=b<<(5*i);return z;}
bool ind(U x,T L,int n){Span S;S.add(x);for(int j=0;j<n;j++)if(!S.add(L[j]))return false;return true;}
struct Gauge{array<U,5> G{};U app(U a){U z=0;for(int k=0;k<5;k++)if(a>>k&1)z^=G[k];return z;}};
vector<T> reps(int n,bool sortGroup){
 vector<Gauge> G;
 if(n==4)for(U a=8;a<16;a++)G.push_back({{1,2,4,a,0}});
 else for(U x=8;x<32;x++)for(U y=8;y<32;y++)if((x>>3)!=(y>>3))G.push_back({{1,2,4,x,y}});
 assert(G.size()==(n==4?8:384));
 set<T> retain;
 for(U a=1;a<(1u<<n);a++)for(U b=1;b<(1u<<n);b++)for(U c=1;c<(1u<<n);c++){
   T L{a,b,c};if(sortGroup&&!is_sorted(L.begin(),L.end()))continue;
   if(ind(1,L,3))retain.insert(L);
 }
 int raw=retain.size();vector<T> O;
 while(retain.size()){
   T L=*retain.begin();O.push_back(L);
   for(auto g:G){
     T U0{g.app(L[0]),g.app(L[1]),g.app(L[2])};
     if(sortGroup)sort(U0.begin(),U0.end());
     retain.erase(U0);
   }
 }
 cout<<"reps "<<n<<' '<<raw<<' '<<O.size()<<endl;
 return O;
}
using Pair=array<U,2>;
Pair ph(int a,int b){return {U(a),U(b)};}

template<class F> void subsets(int n,int k,F f){
 vector<int>s;auto go=[&](auto&&self,int a,int r)->void{
  if(!r){f(s);return;}for(int i=a;i+r<=n;i++){s.push_back(i);self(self,i+1,r-1);s.pop_back();}
 };go(go,0,k);
}
bool indv(U x,const vector<Pair>&L,const vector<int>&S,int k){
 Span H;H.add(x);
 for(int i:S)if(!H.add(L[i][k]))return false;
 return true;
}


struct Ghost{
 U a,g;
 vector<Pair> high;
 vector<U> second;
};
vector<Ghost> ghost_atlas(const vector<Pair>&L,const Span&Mid,bool clean){
 vector<Ghost> out;
 if(!clean){
  map<U,vector<U>> anchors;
  vector<U>V{0};
  for(U x:Mid.E)if(x){size_t n=V.size();for(size_t i=0;i<n;i++)V.push_back(V[i]^x);}
  for(U M:V){
   U u=0;bool ok=true;
   for(int i=0;i<4;i++)if(i!=2){
    U r=(M>>(5*i))&31;
    if(r==4)u|=1u<<i;else if(r)ok=false;
   }
   if(!ok||!u)continue;
   const U row=(M>>10)&31;
   // middle corrected ghost O: u⊗e2 + e2⊗(anchor+e2).
   for(U q:{0u,4u}){
     U a=row^q^4;if(a!=0&&a!=4)anchors[a].push_back(u^q);
   }
  }
  for(const auto &[anchor,S]:anchors){
   U g=d(4,anchor^4),k=Mid.rem(g);vector<Pair>A;
   for(U u=1;u<16;u++)if(u!=4)for(U v=1;v<32;v++)if(v!=4&&Mid.rem(d(u,v))==k)A.push_back(ph(u,v));
   if(A.size()>=2)out.push_back({anchor,g,A,S});
  }
 }else{
  vector<Pair>A;
  for(auto h:L)if(h[0]!=4&&h[1]!=4)A.push_back(h);
  for(U anchor=1;anchor<32;anchor++)if(anchor!=4){
   vector<U>S;for(U u=1;u<16;u++)if(u!=4)S.push_back(u);
   if(A.size()>=2)out.push_back({anchor,d(4,anchor^4),A,S});
  }
 }
 return out;
}
bool test_third(const vector<Ghost>&Atlas,Span&foundation,int maxh,Span&Fghost,vector<U>const&Z,int gh,bool clean,uint64_t &step3,uint64_t &pass){
 for(const auto &[anchor,g,A,seconds]:Atlas){
   if(A.size()<size_t(gh-1))continue;
   U x=d(4,4);
   for(U us:seconds){
     const U vs=clean?0:4;
     Span H0=Fghost,D0=foundation,Z0;
     H0.add(d(us^4,vs^4)^(clean?g:0));
     if(H0.n>maxh)continue;
     for(U q:H0.E)if(q)D0.add(q);
     if(D0.n!=foundation.n+H0.n)continue;
     const U za=d(us,4)^(clean?0:x);
     auto DD=D0;bool dOk=DD.add(za);for(U q:Z)if(!DD.add(q))dOk=false;
     if(!dOk)continue;
     bool suc=false;
     subsets(A.size(),gh-1,[&](const vector<int>&S){
       if(suc)return;
       Span Ua,Va;bool ok=Ua.add(us^(clean?0:4));
       ok=Va.add(vs^(clean?anchor:(anchor^4)))&&ok;
       for(int i:S){
         ok=Ua.add(A[i][0]^(clean?0:4))&&ok;
         ok=Va.add(A[i][1]^(clean?anchor:(anchor^4)))&&ok;
       }
       if(!ok)return;
       ++step3;
       auto H=H0;auto P=foundation;
       for(int i:S)H.add(d(A[i][0]^4,A[i][1]^4)^(clean?g:0));
       if(H.n>maxh)return;
       for(U q:H.E)if(q)P.add(q);
       if(P.n!=foundation.n+H.n)return;
       int t=P.n;
       for(U z:Z)P.add(z);
       P.add(za);
       for(int i:S)P.add(d(A[i][0],4)^(clean?0:x));
       if(P.n!=t+9)return;
       cout<<"PASSES ghost count "<<gh<<" ghost dim "<<H.n<<" anchor "<<anchor<<" second "<<us<<':'<<vs<<" high";
       for(int i:S)cout<<' '<<A[i][0]<<':'<<A[i][1];cout<<endl;
       ++pass;suc=true;
     });
     if(suc)return true;
   }
 }
 return false;
}
int main(int argc,char**argv){
 auto A=reps(4,true),B=reps(5,false);int lo=stoi(argv[1]),hi=stoi(argv[2]),middle=stoi(argv[3]),maxh=9-middle;bool clean=stoi(argv[4]);assert(middle==3||middle==4);
 Span E0;for(int i=0;i<2;i++)E0.add(d(1u<<i,1u<<i));
 uint64_t charts=0,cos=0,cap0=0,step2=0,step3=0,pass=0;
 for(int h=max(0,lo);h<min(int(A.size()),hi);h++){
   auto Ux=A[h];
   for(T V:B){
     charts++;
     vector<Pair> L0;Span L1,La=E0,L2;vector<U> Z;
     for(int i=0;i<3;i++){
       L0.push_back(ph(Ux[i],V[i]));
       L1.add(d(Ux[i],V[i]));La.add(d(Ux[i],V[i]));
       L2.add(d(1^Ux[i],1^V[i]));Z.push_back(d(1,V[i]));
     }
     if(La.n!=5||L1.n!=3||L2.n!=3)continue;
     map<U,vector<Pair>>C;
     for(U a=1;a<16;a++)for(U b=1;b<32;b++){
       U z=L1.rem(d(a,b));if(z&&middle==4)C[z].push_back(ph(a,b));
     }
     if(middle==3)C[0]={};
     for(const auto &[z,S]:C){
       ++cos;
       Span F=La;F.add(z);
       if(F.n!=middle+2)continue;
       Span D0=F;for(U y:L2.E)if(y)D0.add(y);
       if(D0.n!=middle+5)continue;
       int z0=D0.n;for(U q:Z)D0.add(q);if(D0.n!=z0+3)continue;
       ++cap0;
       vector<Pair> L=L0;L.insert(L.end(),S.begin(),S.end());
     Span Mid=L1;if(z)Mid.add(z);auto Atlas=ghost_atlas(L,Mid,clean);if(Atlas.empty())continue;
       for(int sz=2;sz<=3;sz++){
       bool ok=false;
       subsets(L.size(),sz,[&](const vector<int>&S){
         if(ok||!indv(2,L,S,0)||!indv(2,L,S,1))return;
         ++step2;Span H=L2;vector<U> Z1=Z;
         for(int k:S){H.add(d(2^L[k][0],2^L[k][1]));Z1.push_back(d(2,L[k][1]));}
         if(H.n>maxh)return;
         Span F2=F;for(U q:H.E)if(q)F2.add(q);
         if(F2.n!=F.n+H.n)return;
         int b0=F2.n;for(U q:Z1)F2.add(q);
         if(F2.n!=b0+3+sz)return;
         if(test_third(Atlas,F,maxh,H,Z1,6-sz,clean,step3,pass)){
           cout<<"CASE FIRST";for(int i=0;i<3;i++)cout<<' '<<Ux[i]<<' '<<V[i];cout<<" SECOND";for(int i:S)cout<<' '<<L[i][0]<<' '<<L[i][1];
           cout<<" coset "<<z<<endl;ok=true;
         }
       });
       if(ok)return 0;
      }
     }
   }
   cout<<"progress "<<h<<" charts "<<charts<<" cosets "<<cos<<" first "<<cap0<<" second "<<step2<<" third "<<step3<<" pass "<<pass<<endl;
 }
 cout<<"SUMMARY middle "<<middle<<" clean "<<clean<<" charts "<<charts<<" cosets "<<cos<<" first "<<cap0<<" second "<<step2<<" third "<<step3<<" pass "<<pass<<endl;
}
