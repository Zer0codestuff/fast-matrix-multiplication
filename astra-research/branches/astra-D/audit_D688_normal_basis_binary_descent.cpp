#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
struct E{array<unsigned,32>B{};unsigned r=0;
 void add(unsigned x){while(x){int j=31-__builtin_clz(x);if(B[j])x^=B[j];else{B[j]=x;++r;return;}}}
};
int D,Mask,G;
unsigned mul(unsigned x,unsigned y){
 unsigned z=0;
 for(;y;y>>=1){if(y&1)z^=x;x<<=1;if(x&(1<<D))x^=G;}
 return z;
}
int deg(unsigned a){return a?31-__builtin_clz(a):-1;}
unsigned mod(unsigned a,unsigned b){const int j=deg(b);while(a&&deg(a)>=j)a^=b<<(deg(a)-j);return a;}
bool ir(unsigned f){
 for(unsigned h=2;h<(1u<<(D/2+1));h++)if(!mod(f,h))return false;
 return true;
}
int main(int argc,char**argv){
 D=stoi(argv[1]);Mask=(1<<D)-1;G=(1<<D)+1;while(!ir(G))G+=2;
 vector<array<unsigned,24>> Fro(1<<D);vector<unsigned>nor,orb,trace(1<<D);
 for(unsigned x=0;x<(1u<<D);x++){
  E M;unsigned w=x,m=x;
  for(int j=0;j<D;j++){Fro[x][j]=w;M.add(w);trace[x]^=w;m=min(m,w);w=mul(w,w);}
  assert(trace[x]<=1);
  if(M.r==unsigned(D)){nor.push_back(x);if(m==x)orb.push_back(x);}
 }
 vector<pair<int,int>>bad;
 unsigned lim=(1u<<(D/2-1))-1;
 for(int s=0;s<D;s++)for(int t=0;t<D;t++){
  unsigned b=-1;
  for(int j:{0,s,t})b=min(b,(1u<<((D-j)%D))+(1u<<((D+s-j)%D))+(1u<<((D+t-j)%D)));
  if(b>lim)bad.push_back({(D-t)%D,(D+s-t)%D});
 }
 // Deterministic reorder irrelevant to completeness.
 uint64_t pairs=0,shorts=0,nsolutions=0,opts=0;
 int minrank=D;
 for(unsigned a:orb)for(unsigned b:nor){
  ++pairs; E M;
  for(auto [r,s]:bad){
   M.add(mul(Fro[a][r],Fro[b][s]));
   if(M.r==unsigned(D))break;
  }
  minrank=min(minrank,int(M.r));
  if(M.r==unsigned(D))continue;
  ++shorts;
  for(unsigned c:nor){
   bool ok=true;
   for(unsigned u:M.B)if(trace[mul(c,u)]){ok=false;break;}
   if(ok){++nsolutions;if(nsolutions<=15)cout<<"WITNESS "<<a<<' '<<b<<' '<<c<<" rank "<<M.r<<endl;}
  }
 }
 cout<<"SUMMARY m "<<D<<" polynomial "<<G<<" normal "<<nor.size()<<" orbit "<<orb.size()
     <<" forbidden "<<bad.size()<<" pairs "<<pairs<<" minrank "<<minrank<<" short "<<shorts
     <<" solutions "<<nsolutions<<endl;
}
