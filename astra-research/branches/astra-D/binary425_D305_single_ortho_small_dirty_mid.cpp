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
 U rem(U x){U z=0;for(;x;){int k=31-__builtin_clz(x);if(E[k])x^=E[k];else{z^=1u<<k;x^=1u<<k;}}return z;}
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
bool test_third(const vector<Pair>&L,Span&foundation,int maxh,Span&Fghost,vector<U>const&Z,int gh,uint64_t &step3,uint64_t &pass){
 bool ok=false;
 subsets(L.size(),gh,[&](const vector<int>&S){
   if(ok)return;
   for(int i:S)if(L[i][0]==4||L[i][1]==4)return;
   // For g=4 the ghost is outside L, so no independence mod its tag
   // is assumed. The actual diagonal quotient test handles it.
   {Span A,B;for(int i:S)if(!A.add(L[i][0]^4)||!B.add(L[i][1]^4))return;}
   ++step3;
   Span P=foundation;Span H=Fghost;
   for(int i:S)H.add(d(L[i][0]^4,L[i][1]^4));
   if(H.n>maxh) return;
   for(U q:H.E)if(q)P.add(q);
   if(P.n!=foundation.n+H.n) return;
   if(gh==4&&!P.rem(d(4,4)))return;
   int t=P.n;
   for(U z:Z) P.add(z);
   for(int i:S)P.add(d(4,L[i][1])^d(4,4));
   if(P.n!=t+9)return;
   ++pass;ok=true;
   cout<<"PASSES ghost count "<<gh<<" tag";
   for(int i:S)cout<<' '<<L[i][0]<<':'<<L[i][1];
   cout<<" ghost palette "<<H.n<<endl;
 });
 return ok;
}
int main(int argc,char**argv){
 auto A=reps(4,true),B=reps(5,false);int lo=stoi(argv[1]),hi=stoi(argv[2]),middle=stoi(argv[3]),maxh=9-middle;assert(middle==3||middle==4);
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
     Span Hmid=L1;if(z)Hmid.add(z);
     vector<Pair> Ghost;
     for(U a=1;a<16;a++)for(U b=1;b<32;b++)if(!Hmid.rem(d(a,b)^d(4,4)))Ghost.push_back(ph(a,b));
     if(Ghost.empty())continue;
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
         if(test_third(Ghost,F,maxh,H,Z1,6-sz,step3,pass)){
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
 cout<<"SUMMARY middle "<<middle<<" charts "<<charts<<" cosets "<<cos<<" first "<<cap0<<" second "<<step2<<" third "<<step3<<" pass "<<pass<<endl;
}
