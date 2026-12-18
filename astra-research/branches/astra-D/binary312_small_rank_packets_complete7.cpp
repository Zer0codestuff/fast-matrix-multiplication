#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
using namespace std;
using u=uint64_t;
struct pack{
 u w[5]{};
 pack& operator|=(const pack&p){for(int i=0;i<5;i++)w[i]|=p.w[i];return *this;}
 pack& operator&=(const pack&p){for(int i=0;i<5;i++)w[i]&=p.w[i];return *this;}
 pack operator&(const pack&p)const{auto q=*this;q&=p;return q;}
 pack operator|(const pack&p)const{auto q=*this;q|=p;return q;}
 void set(int j){w[j>>6]|=1ull<<(j&63);}
 void unset(int j){w[j>>6]&=~(1ull<<(j&63));}
 bool zero()const{return !(w[0]|w[1]|w[2]|w[3]|w[4]);}
};
struct lin{
 u R[7]{};int n=0;
 void add(u x){
  for(int j=0;j<n&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1)x^=R[j];
  if(x)R[n++]=x;
 }
};
using triple=array<u,3>;
struct depf{
 u R[7]{};int m[7]{},r=0,dep=0;
 void add(u x,int f){
  for(int j=0;j<r&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1){x^=R[j];f^=m[j];}
  if(x){R[r]=x;m[r]=f;r++;}
  else dep|=f;
 }
};
int main(){
 int n;cin>>n;vector<triple>T(n);unordered_map<u,pack>M[3];
 for(int i=0;i<n;i++)for(int h=0;h<3;h++){cin>>T[i][h];M[h][T[i][h]].set(i);}
 array<int,6>P{};unordered_set<u>S;
 size_t count=0,pot=0,dupe=0,nonpeel=0;long tallies[7]{};
 while(cin>>P[0]>>P[1]>>P[2]>>P[3]>>P[4]>>P[5]){
   count++;
   pack G[3];lin L[3];int mx=0;
   for(int h=0;h<3;h++){
      for(int i:P)L[h].add(T[i][h]);mx=max(mx,L[h].n);
      u x=0;
      for(int t=1;t<(1<<L[h].n);t++){
         x^=L[h].R[__builtin_ctz(t)];auto y=M[h].find(x);if(y!=M[h].end())G[h]|=y->second;
      }
   }
   if(mx>=6)return 2;
   pack R= (G[0]&G[1]) | (G[0]&G[2]) | (G[1]&G[2]);
   for(int h=0;h<3;h++)if(L[h].n==5)R&=G[h];
   for(int i:P)R.unset(i);
   for(int j=0;j<5;j++){
      u x=R.w[j];
      while(x){
         int a=64*j+__builtin_ctzll(x);x^=x&-x;pot++;
         const u v=((u(P[0])<<45)|(u(P[1])<<36)|(u(P[2])<<27)|(u(P[3])<<18)|(u(P[4])<<9)|u(P[5]));
         // Canonicalize; collisions are checked exactly in a 63-bit packing.
         array<int,7>Q={P[0],P[1],P[2],P[3],P[4],P[5],a};sort(Q.begin(),Q.end());
         u key=0;for(int z:Q)key=(key<<9)|z;
         if(!S.insert(key).second){dupe++;continue;}
         depf F[3];for(int h=0;h<3;h++)for(int i=0;i<7;i++)F[h].add(T[Q[i]][h],1<<i);
         bool peel=false;
         for(int i=0;i<7;i++)if((!(F[0].dep>>i&1))+(!(F[1].dep>>i&1))+(!(F[2].dep>>i&1))>=2){peel=true;break;}
         if(peel)continue;
         tallies[max({F[0].r,F[1].r,F[2].r})]++;
         ++nonpeel;
         for(int z:Q)cout<<z<<' ';cout<<'\n';
      }
   }
   if(count%250000==0)cerr<<"seen "<<count<<" eligible "<<pot<<" unique "<<S.size()<<" no peel "<<nonpeel<<endl;
 }
 cerr<<"seen "<<count<<" eligible "<<pot<<" unique "<<S.size()<<" duplicates "<<dupe<<" no peel "<<nonpeel<<endl;
 for(int h=0;h<7;h++)if(tallies[h])cerr<<"max marginal "<<h<<" count "<<tallies[h]<<endl;
}
