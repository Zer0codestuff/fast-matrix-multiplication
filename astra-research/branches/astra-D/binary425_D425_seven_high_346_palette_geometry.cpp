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
struct Stage{Span P,H;vector<U>Z;};
bool enter(const vector<Pair>&L,int tag,const vector<int>&D,const Span&F,const Span&H0,const vector<U>&Z0,Stage&S){
 T aa{},bb{};for(size_t i=0;i<D.size();i++){aa[i]=L[D[i]][0];bb[i]=L[D[i]][1];}
 const U a=1u<<tag,b=1u<<tag;
 if(!ind(a,aa,int(D.size()))||!ind(b,bb,int(D.size())))return false;
 S={F,H0,Z0};for(size_t k=0;k<D.size();k++){S.H.add(d(a^aa[k],b^bb[k]));S.Z.push_back(d(a,bb[k]));}
 if(S.H.n>6)return false;
 for(U u:S.H.E)if(u)S.P.add(u);if(S.P.n!=7+S.H.n)return false;
 int r=S.P.n;for(U u:S.Z)S.P.add(u);return S.P.n==r+int(S.Z.size());
}
vector<vector<int>> choose(int m,int d){
 vector<vector<int>> R;vector<int>E;auto dfs=[&](auto&&self,int s)->void{if(int(E.size())==d){R.push_back(E);return;}for(int k=s;k+d-int(E.size())<=m;k++){E.push_back(k);self(self,k+1);E.pop_back();}};dfs(dfs,0);return R;
}
int main(int argc,char**argv){
 auto A=reps(4,true),B=reps(5,false);int lo=stoi(argv[1]),hi=stoi(argv[2]);
 Span E0;for(int i=0;i<3;i++)E0.add(d(1u<<i,1u<<i));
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
     if(La.n!=6||L1.n!=3||L2.n!=3)continue;
     map<U,vector<Pair>>C;
     for(U a=1;a<16;a++)for(U b=1;b<32;b++){
       U z=L1.rem(d(a,b));if(z)C[z].push_back(ph(a,b));
     }
     for(const auto &[z,S]:C){
       ++cos;
       Span F=La;F.add(z);
       if(F.n!=7)continue;
       Span D0=F;for(U y:L2.E)if(y)D0.add(y);
       if(D0.n!=10)continue;
       int z0=D0.n;for(U q:Z)D0.add(q);if(D0.n!=z0+3)continue;
       ++cap0;
       vector<Pair> L=L0;L.insert(L.end(),S.begin(),S.end());
       int m=L.size();
       for(int n2:{2,3}){
        int n3=4-n2;
        auto A2=choose(m,n2),A3=choose(m,n3);
        for(const auto&A:A2){
         ++step2;Stage S;if(!enter(L,1,A,F,L2,Z,S))continue;
         for(const auto&B:A3){
          ++step3;Stage R;if(!enter(L,2,B,F,S.H,S.Z,R))continue;
          ++pass;
          cout<<"PASS "<<h<<" FIRST";for(int i=0;i<3;i++)cout<<' '<<Ux[i]<<' '<<V[i];cout<<" SECOND";for(auto a:A)cout<<' '<<L[a][0]<<' '<<L[a][1];cout<<" THIRD";for(auto b:B)cout<<' '<<L[b][0]<<' '<<L[b][1];cout<<" COSET "<<z<<" CLEANRANK "<<R.H.n<<endl;
         }
        }
       }
     }
   }
   cout<<"progress "<<h<<" charts "<<charts<<" cosets "<<cos<<" first "<<cap0<<" second "<<step2<<" third "<<step3<<" pass "<<pass<<endl;
 }
 cout<<"SUMMARY charts "<<charts<<" cosets "<<cos<<" first "<<cap0<<" second "<<step2<<" third "<<step3<<" pass "<<pass<<endl;
}
