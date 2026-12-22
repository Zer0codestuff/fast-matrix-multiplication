#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#include <set>
using namespace std;
using U=uint16_t;
U L[16][65536];
U mul(U a,U b){
 return L[a&15][b]|(L[(a>>4)&15][b]<<4)|(L[(a>>8)&15][b]<<8)|(L[(a>>12)&15][b]<<12);
}
U tab[48][48][48];
bool tr(U a){return popcount(unsigned(a&0x8421))%2;}
using I=vector<int>;
bool check(I&a,I&b,I&c,I&d){
 unsigned mask=0;int n=a.size();
 for(int i=0;i<n;i++)if(!(mask>>i&1)){
  int j=i;U q=0x8421;
  do{
   mask|=1u<<j;q=mul(q,tab[a[j]][b[j]][c[j]]);if(!q)return false;j=d[j];
  }while(j!=i);
  if(!tr(q))return false;
 }
 return true;
}
void pr(I&a,I&b,I&c,I&d,const array<int,3>&V){
 cout<<"witness "<<a.size()<<" poles "<<V[0]<<" "<<V[1]<<" "<<V[2]<<"\n";
 for(auto&s:{a,b,c,d})for(int i=0;i<int(s.size());i++)cout<<s[i]<<(i+1==int(s.size())?"\n":" ");
 cout.flush();
}
bool use(const array<int,3>&V){return *min_element(V.begin(),V.end())>=0&&*max_element(V.begin(),V.end())>0;}
int main(){
 for(int a=1;a<16;a++)for(int b=0;b<65536;b++)for(int k=0;k<4;k++)if((a>>k)&1)L[a][b]^=(b>>(4*k))&15;
 int N;cin>>N;mt19937 R(458);
 for(int k=0;k<N;k++){
  int s[3];for(int&r:s)cin>>r;
  cout<<"state ";for(int r:s)cout<<r;
  cout<<endl;
  U A[3][48];array<int,3>E[48];vector<int>valid;
  for(int i=0;i<48;i++){
   for(auto&a:E[i])cin>>a;
   bool q=true;
   for(int a=0;a<3;a++){cin>>A[a][i];if(!A[a][i])q=false;}
   if(q)valid.push_back(i);
  }
  for(int i:valid)for(int j:valid)for(int k:valid)tab[i][j][k]=mul(mul(A[0][i],A[1][j]),A[2][k]);
  bool found=false;set<array<int,3>>V0;
  auto go=[&](I&A0,int many){
   array<int,3>V{};for(int a:A0)for(int j=0;j<3;j++)V[j]+=E[a][j];
   bool good=use(V);
   if(!good&&all_of(V.begin(),V.end(),[](int a){return a<=0;}))return;
   if(!good&&V0.contains(V))return;
   int n=A0.size();I b=A0,c=A0,d(n);for(int i=0;i<n;i++)d[i]=i;
   auto f=[&](){
    if(!check(A0,b,c,d))return false;
    if(good){pr(A0,b,c,d,V);found=true;return true;}
    V0.insert(V);pr(A0,b,c,d,V);return true;
   };
   if(many<0){
    do{do{do{if(f())return;}while(next_permutation(d.begin(),d.end()));}while(next_permutation(c.begin(),c.end()));}while(next_permutation(b.begin(),b.end()));
   }else for(int j=0;j<many;j++){
    shuffle(b.begin(),b.end(),R);shuffle(c.begin(),c.end(),R);shuffle(d.begin(),d.end(),R);if(f())return;
   }
  };
  for(int i:valid){if(found)break;I A0{i};go(A0,-1);}
  for(int i:valid)for(int j:valid)if(!found&&j>=i){I A0{i,j};go(A0,-1);}
  for(int i:valid)for(int j:valid)for(int k:valid)if(!found&&k>=j&&j>=i){I A0{i,j,k};go(A0,-1);}
  for(int n=4;n<=5&&!found;n++)for(int j=0;j<200000&&!found;j++){
   I A0(n);for(int&a:A0)a=valid[R()%valid.size()];
   sort(A0.begin(),A0.end());go(A0,4);
  }
  cout<<"end "<<found<<endl;
 }
}
