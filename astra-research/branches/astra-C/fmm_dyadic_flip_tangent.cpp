#include <array>
#include <vector>
#include <set>
#include <random>
#include <iostream>
#include <fstream>
#include <cstdint>
#include <cassert>
using Term=std::array<int,3>;
using Scheme=std::array<Term,23>;
struct Flip{int i,j,f;};
std::vector<Flip> moves(const Scheme& x){
 std::vector<Flip> r;
 for(int i=0;i<23;i++) for(int j=i+1;j<23;j++){
  int f=-1,k=0; for(int a=0;a<3;a++) if(x[i][a]==x[j][a]){f=a;k++;}
  if(k==1){r.push_back({i,j,f});r.push_back({j,i,f});}
 }
 return r;
}
void flip(Scheme& x,Flip m){
 int g=(m.f+1)%3,h=(m.f+2)%3;
 x[m.i][h]^=x[m.j][h];x[m.j][g]^=x[m.i][g];
}
Term witness(const Scheme& x){
 for(int i=0;i<23;i++) for(int j=i+1;j<23;j++){
  int f=-1,r=0;for(int a=0;a<3;a++) if(x[i][a]==x[j][a]){f=a;r++;}
  if(r!=1) continue; int g=(f+1)%3,h=(f+2)%3;
  for(int k=0;k<23;k++){
   if(x[k][f]==x[i][f]) continue;
   if((x[k][g]==x[i][g]&&x[k][h]==x[j][h])||(x[k][g]==x[j][g]&&x[k][h]==x[i][h]))return {i,j,k};
  }
 }
 return {-1,-1,-1};
}
bool verify(const Scheme& x){
 int a[9][9]={};
 for(auto h:x){
  assert(h[0]>0 && h[1]>0 && h[2]>0);
  for(int i=0;i<9;i++) if(h[0]>>i&1)
   for(int j=0;j<9;j++) if(h[1]>>j&1) a[i][j]^=h[2];
 }
 for(int i=0;i<9;i++) for(int j=0;j<9;j++)
  if(a[i][j]!=(i%3==j/3 ? (1<<(j%3*3+i/3)):0))return false;
 return true;
}
int main(int argc,char**argv){
 std::ifstream in(argv[1]); int tot;in>>tot;std::vector<Scheme> s(tot);
 for(auto &x:s){for(auto &u:x) for(auto &v:u)in>>v;assert(verify(x));}
 auto lim=std::stoull(argv[2]); std::mt19937_64 g(20261219);
 uint64_t valid=0;std::ofstream out(argv[3]);out<<"seed_count "<<tot<<"\n";
 Scheme x=s[0];auto ms=moves(x);for(uint64_t t=0;t<lim;t++){
  if(ms.empty()||t%128==0){x=s[g()%tot];ms=moves(x);}
  if(ms.empty())continue;
  flip(x,ms[g()%ms.size()]);valid++;ms=moves(x);
  if(t%10000==0)assert(verify(x));
  auto w=witness(x);if(w[0]<0)continue;
  assert(verify(x));out<<"witness "<<t<<" "<<valid<<" "<<w[0]<<" "<<w[1]<<" "<<w[2]<<"\n";
  for(auto u:x){for(auto v:u)out<<v<<" ";out<<"\n";}
  std::cout<<"witness "<<t<<" "<<valid<<"\n";return 0;
 }
 out<<"verified_sample_flips "<<valid<<"\n";
 std::cout<<tot<<" seeds, "<<valid<<" flips, no witness\n";
}
