#include <cassert>
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
using namespace std;
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);
 int na,nb,nc,d,g,maxscore;cin>>na>>nb>>nc>>d>>g>>maxscore;
 vector<int>P(d*d*d);auto id=[d](int a,int b,int c){return (a*d+b)*d+c;};for(int a=1;a<d;++a)for(int b=a;b<d;++b)for(int c=b;c<d;++c){int s;cin>>s;array<int,3>t={a,b,c};do P[id(t[0],t[1],t[2])]=s;while(next_permutation(t.begin(),t.end()));}
 auto scan=[&](int n){vector<uint8_t>D(size_t(n)*g);for(auto &h:D){int x;cin>>x;assert(x>=0&&x<d);h=x;}return D;};
 auto A=scan(na),B=scan(nb),C=scan(nc);vector<int>offset(g),minimum(nc),minC(g,d);
 for(int j=0;j<nc;j++)for(int k=0;k<g;k++)minC[k]=min(minC[k],int(C[j*g+k]));
 int ia=-1,ib=-1,ic=-1;uint64_t cases=0,pairs=0;
 for(int i=0;i<na;i++)for(int j=0;j<nb;j++){
   int LB=0;for(int k=0;k<g;k++){const int z=id(A[i*g+k],B[j*g+k],0);offset[k]=z;LB+=P[z+minC[k]];}if(LB>=maxscore)continue;++pairs;
   const uint8_t* v=C.data();for(int k=0;k<nc;k++,v+=g){
      int s=0;for(int u=0;u<g;u++)s+=P[offset[u]+v[u]];
      if(s>0&&s<maxscore){maxscore=s;ia=i;ib=j;ic=k;}
   }cases+=nc;
 }
 cout<<maxscore<<' '<<ia<<' '<<ib<<' '<<ic<<' '<<pairs<<' '<<cases<<endl;
}
