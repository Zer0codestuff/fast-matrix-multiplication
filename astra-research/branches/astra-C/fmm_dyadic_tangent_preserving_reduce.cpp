#include <array>
#include <vector>
#include <random>
#include <iostream>
#include <fstream>
#include <cassert>
using Term=std::array<int,3>;
using Scheme=std::vector<Term>;
struct Flip{int i,j,f;};
bool valid(const Scheme& x){
 int a[9][9]={};
 for(auto h:x){
  if(h[0]<=0||h[1]<=0||h[2]<=0)return false;
  for(int i=0;i<9;i++) if(h[0]>>i&1)
   for(int j=0;j<9;j++) if(h[1]>>j&1) a[i][j]^=h[2];
 }
 for(int i=0;i<9;i++) for(int j=0;j<9;j++)
  if(a[i][j]!=(i%3==j/3 ? (1<<(j%3*3+i/3)):0))return false;
 return true;
}
bool reduce(Scheme& x){
 for(int i=3;i<(int)x.size();i++) for(int j=i+1;j<(int)x.size();j++){
  int f=-1,k=0; for(int a=0;a<3;a++) if(x[i][a]!=x[j][a]){f=a;k++;}
  if(k==1){x[i][f]^=x[j][f];x.erase(x.begin()+j);return true;}
  if(k==0){x.erase(x.begin()+j);x.erase(x.begin()+i);return true;}
 }
 return false;
}
std::vector<Flip> moves(const Scheme& x){
 std::vector<Flip> r;
 for(int i=3;i<(int)x.size();i++) for(int j=i+1;j<(int)x.size();j++){
  int f=-1,k=0; for(int a=0;a<3;a++) if(x[i][a]==x[j][a]){f=a;k++;}
  if(k==1){r.push_back({i,j,f});r.push_back({j,i,f});}
 }
 return r;
}
void flip(Scheme& x,Flip m){
 int g=(m.f+1)%3,h=(m.f+2)%3;
 x[m.i][h]^=x[m.j][h];x[m.j][g]^=x[m.i][g];
}
int main(int argc,char**argv){
 std::ifstream in(argv[1]); int tot;in>>tot;std::vector<Scheme> s(tot,Scheme(24));
 for(auto &x:s){for(auto &u:x) for(auto &v:u)in>>v;assert(valid(x));}
 auto lim=std::stoull(argv[2]); std::mt19937_64 g(2026121994);
 uint64_t count=0;std::ofstream out(argv[3]);out<<"seed_count "<<tot<<"\n";
 Scheme x;size_t id=0;
 for(uint64_t t=0;t<lim;t++){
  if(t%128==0){id=g()%tot;x=s[id];}
  auto ms=moves(x);if(ms.empty())continue;
  flip(x,ms[g()%ms.size()]);count++;
  if(t%10000==0)assert(valid(x));
  if(!reduce(x))continue;
  assert(x.size()==23&&valid(x));
  out<<"witness "<<t<<" "<<count<<" source "<<id<<"\n";
  for(auto u:x){for(auto v:u)out<<v<<" ";out<<"\n";}
  std::cout<<"witness "<<t<<" "<<count<<" "<<id<<"\n";return 0;
 }
 out<<"verified_sample_flips "<<count<<"\n";
 std::cout<<tot<<" seeds, "<<count<<" flips, no witness\n";
}
