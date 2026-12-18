#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_set>
#include <string>
using namespace std;
using u=uint64_t;
struct tri { u R[8]{};int m[8]{},r=0,dep=0;
 void add(u x,int f){for(int j=0;j<r&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1){x^=R[j];f^=m[j];}
   if(x){R[r]=x;m[r]=f;r++;}else dep|=f;}
 pair<u,int> quotient(u x)const{
   int f=0;for(int j=0;j<r&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1){x^=R[j];f^=m[j];}
   return {x,f};
 }
};
using triple=array<u,3>;
struct hash8 {
 size_t operator()(const array<int,8>& t)const{
  u r=0x9e3779b97f4a7c15ull;for(int x:t)r^=(x+r*0x2036a68cb59663bfULL)<<1;return r;
 }
};
int main(int argc,char**argv){
 int n,depth,peel_max;
 cin>>n;vector<triple>T(n);for(auto&t:T)for(u& x:t)cin>>x;
 cin>>depth>>peel_max;
 unordered_set<array<int,8>,hash8>S;
 size_t count=0,seed=0,pass=0,trial=0,repeat=0;long tallies[7]{};
 array<int,8>P{};
 while(cin>>P[0]){
    for(int j=1;j<depth;j++)cin>>P[j];
    count++;
    tri M[3];for(int h=0;h<3;h++)for(int i=0;i<depth;i++)M[h].add(T[P[i]][h],1<<i);
    int peeled=0;
    for(int i=0;i<depth;i++)if((!(M[0].dep>>i&1))+(!(M[1].dep>>i&1))+(!(M[2].dep>>i&1))>=2)peeled++;
    if(peeled>peel_max)continue;
    seed++;
    vector<int>I;for(int j=0;j<n;j++)if(find(P.begin(),P.begin()+depth,j)==P.begin()+depth)I.push_back(j);
    vector<array<pair<u,int>,3>>V(n);
    for(int j:I)for(int h=0;h<3;h++)V[j][h]=M[h].quotient(T[j][h]);
    auto pair_probe=[&](int a,int b){
      trial++;
      int dep[3]={},ranks[3]={};
      for(int h=0;h<3;h++){
         auto [q,f]=V[a][h];auto [v,g]=b>=0?V[b][h]:pair<u,int>{0,0};
         int new_ranks=int(q!=0)+int(v&&v!=q);
         ranks[h]=M[h].r+new_ranks;
         if(ranks[h]>6)return;
         dep[h]=M[h].dep;
         if(!q)dep[h]|=(1<<depth)|f;
         if(!v&&b>=0)dep[h]|=(2<<depth)|g;
         if(q&&q==v)dep[h]|=(3<<depth)|(f^g);
      }
      for(int i=0;i<8;i++)if((!(dep[0]>>i&1))+(!(dep[1]>>i&1))+(!(dep[2]>>i&1))>=2)return;
      array<int,8>Q=P;Q[depth]=a;if(b>=0)Q[depth+1]=b;sort(Q.begin(),Q.end());
      if(!S.insert(Q).second){repeat++;return;}
      ++pass;
      ++tallies[max({ranks[0],ranks[1],ranks[2]})];
      for(int z:Q)cout<<z<<' ';cout<<'\n';
    };
    if(depth==7){for(int j:I)pair_probe(j,-1);}
    if(depth==6){for(size_t i=0;i<I.size();i++)for(size_t j=i+1;j<I.size();j++)pair_probe(I[i],I[j]);}
 }
 cerr<<"source "<<count<<" seed "<<seed<<" tests "<<trial<<" unique no peel "<<pass<<" repeat "<<repeat<<endl;
 for(int k=0;k<7;k++)if(tallies[k])cerr<<"max marginal "<<k<<' '<<tallies[k]<<endl;
}
