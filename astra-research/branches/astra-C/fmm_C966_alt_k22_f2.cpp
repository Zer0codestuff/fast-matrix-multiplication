#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <iomanip>
using namespace std;
using U=uint16_t;
int put(array<U,16>& b,U x){
 while(x){int i=31-__builtin_clz((unsigned)x); if(!b[i]){b[i]=x;return 1;} x^=b[i];}
 return 0;
}
int main(){
 vector<U> ss;
 for(int i=0;i<2;i++) for(int j=2;j<4;j++) ss.push_back((1<<(4*i+j))|(1<<(4*j+i)));
 array<U,16> proj{};
 for(U x:ss) put(proj,x);
 auto quotient=[&](U x){for(int i=15;i>=0;i--)if(proj[i]&&(x&(1<<i)))x^=proj[i];return x;};
 vector<vector<U>> groups(1<<16);
 vector<U> gs;
 for(int a=1;a<16;a++) for(int b=1;b<16;b++){
  U mat=0;
  for(int i=0;i<4;i++)if(a>>i&1) mat|=b<<(4*i);
  if(groups[quotient(mat)].empty()) gs.push_back(quotient(mat));
  groups[quotient(mat)].push_back(mat);
 }
 sort(gs.begin(),gs.end());
 size_t triples=0,dependent=0; array<size_t,8> counts{};
 for(size_t i=0;i<gs.size();i++) for(size_t j=0;j<i;j++) for(size_t k=0;k<j;k++){
  U a=gs[i],b=gs[j],c=gs[k];
  if(!a||!b||!c||(a^b)==c){dependent++; continue;}
  array<U,8> z={0,a,b,c,U(a^b),U(a^c),U(b^c),U(a^b^c)};
  array<U,16> bas{};
  vector<U> wt;
  for(U x:z)for(U y:groups[x])if(put(bas,y))wt.push_back(y);
  counts[wt.size()]++;
  triples++;
  if(wt.size()==7){
   for(U x:ss) if(put(bas,x)) return 3;
   cout<<"Witness: ";for(U x:wt)cout<<hex<<x<<" ";cout<<dec<<'\n';
   cout<<"Tested triples "<<triples<<'\n';return 0;
  }
 }
 cout<<"quotient groups "<<gs.size()<<" zero size "<<groups[0].size()<<" tested "<<triples<<" dependent "<<dependent<<'\n';
 for(size_t i=0;i<counts.size();i++)cout<<i<<' '<<counts[i]<<'\n';
 return 0;
}
