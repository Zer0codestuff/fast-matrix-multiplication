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
bool test_third(const vector<Pair>&L,int tag,Span&foundation,int maxh,Span&Fghost,vector<U>const&Z,uint64_t &step3,uint64_t &pass){
 for(int i=0;i<int(L.size());i++)for(int j=i+1;j<int(L.size());j++)for(int k=j+1;k<int(L.size());k++){
   T U0{L[i][0],L[j][0],L[k][0]},V0{L[i][1],L[j][1],L[k][1]};U a=1u<<tag,b=1u<<tag;
   if(!ind(a,U0,3)||!ind(b,V0,3))continue;
   ++step3;
   Span P=foundation;Span H=Fghost;
   for(int k=0;k<3;k++)H.add(d(U0[k]^a,V0[k]^b));
   if(H.n>maxh)continue;
   for(U q:H.E)if(q)P.add(q);
   if(P.n!=foundation.n+H.n-1||P.n>11)continue;
   int t=P.n;
   for(U z:Z) P.add(z);
   for(int k=0;k<3;k++)P.add(d(a,V0[k]));
   if(P.n!=t+9)continue;
   ++pass;
   cout<<"PASSES third "<<U0[0]<<' '<<V0[0]<<' '<<U0[1]<<' '<<V0[1]<<' '<<U0[2]<<' '<<V0[2]<<" ghost "<<H.n<<" combined "<<t<<endl;
   return true;
 }
 return false;
}

int main(int argc,char**argv){
 auto A=reps(4,true),B=reps(5,false);int lo=stoi(argv[1]),hi=stoi(argv[2]),middle=stoi(argv[3]),maxh=10-middle;
 assert(middle==4||middle==5);
 Span E0;for(int i=0;i<3;i++)E0.add(d(1u<<i,1u<<i));
 uint64_t charts=0,cos=0,cap0=0,step2=0,step3=0,pass=0;
 for(int h=max(0,lo);h<min(int(A.size()),hi);h++){
   auto Ux=A[h];
   for(T V:B){
     charts++;
     vector<Pair> L0;Span L1,La=E0,L2;vector<U> Z;
     L1.add(d(1,1));L2.add(d(1,1));
     for(int i=0;i<3;i++){
       L1.add(d(Ux[i],V[i]));La.add(d(Ux[i],V[i]));
       L2.add(d(1^Ux[i],1^V[i]));Z.push_back(d(1,V[i]));
     }
     if(La.n!=6||L1.n!=4||L2.n!=4)continue;
     map<U,vector<Pair>>C;
     for(U a=1;a<16;a++)for(U b=1;b<32;b++){
       U z=L1.rem(d(a,b));
       if(!z)L0.push_back(ph(a,b));
       else if(middle==5)C[z].push_back(ph(a,b));
     }
     if(middle==4)C[0]={};
     for(const auto &[z,S]:C){
       ++cos;
       Span F=La;if(z)F.add(z);
       if(F.n!=middle+2)continue;
       Span D0=F;for(U y:L2.E)if(y)D0.add(y);
       if(D0.n!=middle+5)continue;
       int z0=D0.n;for(U q:Z)D0.add(q);if(D0.n!=z0+3)continue;
       ++cap0;
       vector<Pair>L=L0;L.insert(L.end(),S.begin(),S.end());
       int m=L.size();
       for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int c=b+1;c<m;c++){
         T U1{L[a][0],L[b][0],L[c][0]},V1{L[a][1],L[b][1],L[c][1]};
         if(!ind(2,U1,3)||!ind(2,V1,3))continue;
         ++step2;Span H=L2;vector<U>Z1=Z;
         for(int k=0;k<3;k++){H.add(d(2^U1[k],2^V1[k]));Z1.push_back(d(2,V1[k]));}
         if(H.n>maxh)continue;
         Span F2=F;for(U q:H.E)if(q)F2.add(q);
         if(F2.n!=F.n+H.n-1)continue;
         int k0=F2.n;for(U q:Z1)F2.add(q);
         if(F2.n!=k0+6)continue;
         if(test_third(L,2,F,maxh,H,Z1,step3,pass)){
           cout<<"CASE FIRST";for(int i=0;i<3;i++)cout<<' '<<Ux[i]<<' '<<V[i];cout<<" SECOND";for(int i=0;i<3;i++)cout<<' '<<U1[i]<<' '<<V1[i];
           cout<<" coset "<<z<<endl;return 0;
         }
       }
     }
   }
   cout<<"progress "<<h<<" charts "<<charts<<" cosets "<<cos<<" first "<<cap0<<" second "<<step2<<" third "<<step3<<" pass "<<pass<<endl;
 }
 cout<<"SUMMARY middle "<<middle<<" charts "<<charts<<" cosets "<<cos<<" first "<<cap0<<" second "<<step2<<" third "<<step3<<" pass "<<pass<<endl;
}
