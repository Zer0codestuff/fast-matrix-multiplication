#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;
using Basis=array<U,11>;
struct E{array<U,15>P{};int r=0;void add(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}};
U dy(U a,U b){U z=0;for(U i=0;i<3;i++)if(a>>i&1)z^=b<<(5*i);return z;}
template<size_t z> U gl(U a,const array<U,z>&g){U b=0;for(U i=0;i<z;i++)if(a>>i&1)b^=g[i];return b;}
template<size_t z> unsigned rk(const array<U,z>&g){E p;for(U a:g)p.add(a);return p.r;}
Basis parse(string s){
 assert(s.starts_with("PASS "));Basis G{};const char*t=s.c_str()+5;
 auto rd=[&](){while(*t==' ')++t;U u=0;while(*t>='0'&&*t<='9')u=u*10+(*t++-'0');assert(u);return u;};
 for(U &v:G){U a=rd(),b=rd();assert(a<8&&b<32);v=a|(b<<3);}
 return G;
}
int main(int argc,char**argv){
 ifstream in(argv[1]),mp(argv[2]);ofstream reps(argv[3]);assert(in&&mp&&reps);
 string s,l;U id=0,all=0,iso=0,n=0;map<U,E>D;
 while(getline(in,s))if(s.starts_with("PASS ")){
  ++all;assert(getline(mp,l));Basis G=parse(s);istringstream I(l);string type;I>>type>>id;assert(id==all);
  if(type=="REP"){
   auto q=l.find(" PASS ");assert(q!=string::npos);assert(G==parse(l.substr(q+1)));
   E F;for(U x:G)F.add(dy(x&7,x>>3));assert(F.r==11);D.emplace(id,F);++n;reps<<l<<'\n';
  } else {
   assert(type=="ISO");U p;string a,b;array<U,3>A;array<U,5>B;
   I>>p>>a;assert(a=="A"&&D.contains(p));for(U&u:A)I>>u;I>>b;assert(b=="B");for(U&u:B)I>>u;assert(I);
   assert(rk(A)==3&&rk(B)==5);
   E F=D.at(p),H;for(U x:G){U y=dy(gl(x&7,A),gl(x>>3,B));H.add(y);F.add(y);}
   assert(H.r==11&&F.r==11);++iso;
  }
 }
 assert(all==456053&&all==n+iso);assert(getline(mp,l)&&l.starts_with("SUMMARY "));assert(!getline(mp,l));
 cout<<"COVERAGE "<<all<<" actual_iso "<<iso<<" reps "<<n<<" rank 11\n";
}
