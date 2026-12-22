#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <tuple>
#include <vector>
using namespace std;
constexpr int m[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
uint16_t S[4][65536];
struct Atom{array<uint16_t,3> f;int w=1;};
using Tape=vector<Atom>;
bool nc(Atom& a){
 if(!a.w)return false;
 for(auto&u:a.f){
  if(!u)return false;
  int i=countr_zero(u)/2,v=(u>>(2*i))&3;
  a.w=m[a.w][v];u=S[m[v][v]][u];
 }
 return true;
}
bool nv(Atom&a,int j){
 if(!a.w||!a.f[j])return false;
 auto&u=a.f[j];int i=countr_zero(u)/2,v=(u>>(2*i))&3;
 a.w=m[a.w][v];u=S[m[v][v]][u];return true;
}
void reduce(Tape&A){
 for(int i=0;i<int(A.size());i++)if(!A[i].w){A[i]=A.back();A.pop_back();i--;}
 bool change=true;
 while(change){
  change=false;
  for(int i=0;i<int(A.size())&&!change;i++)for(int j=i+1;j<int(A.size())&&!change;j++){
   int eq=0,h=-1;for(int a=0;a<3;a++)if(A[i].f[a]==A[j].f[a])eq++;else h=a;
   if(eq<2)continue;
   if(eq==3)A[i].w^=A[j].w;
   else{
    A[i].f[h]=S[A[i].w][A[i].f[h]]^S[A[j].w][A[j].f[h]];A[i].w=1;
    if(!nv(A[i],h))A[i].w=0;
   }
   A[j]=A.back();A.pop_back();
   if(!A[i].w){A[i]=A.back();A.pop_back();}
   change=true;
  }
 }
}
array<int,512> expand(const Tape&A){
 array<int,512>X{};
 for(auto&s:A)for(int i=0;i<8;i++)for(int j=0;j<8;j++)for(int k=0;k<8;k++)
  X[64*i+8*j+k]^=m[s.w][m[m[(s.f[0]>>(2*i))&3][(s.f[1]>>(2*j))&3]][(s.f[2]>>(2*k))&3]];
 return X;
}
void show(const Tape&A,int l){
 cout<<"verified GF4 rank "<<A.size()<<" iteration "<<l<<endl;
 for(auto&s:A)cout<<s.f[0]<<" "<<s.f[1]<<" "<<s.f[2]<<" "<<s.w<<"\n";
 cout.flush();
}
bool flip(Tape&A,int i,int j,int h,mt19937&R){
 assert(A[i].f[h]==A[j].f[h]&&i!=j);
 if(R()&1)swap(i,j);
 int u=(h+1)%3,v=(h+2)%3;if(R()&1)swap(u,v);
 // rank-2 dyad replacement with ordered alpha, beta=alpha*(w_i/w_j)
 int a=1+R()%3,b=m[m[a][A[i].w]][m[A[j].w][A[j].w]];
 uint16_t x=A[i].f[v],y=A[j].f[u];
 A[i].f[u]^=S[a][y];
 A[j].f[v]^=S[b][x];
 if(!nv(A[i],u))A[i].w=0;
 if(!nv(A[j],v))A[j].w=0;
 return true;
}
int main(int argc,char**argv){
 for(int i=0;i<65536;i++)for(int a=1;a<4;a++)for(int j=0;j<8;j++)
  S[a][i]|=m[a][(i>>(2*j))&3]<<(2*j);
 int steps=argc>1?stoi(argv[1]):1000000,max_add=argc>2?stoi(argv[2]):2,lim=argc>3?stoi(argv[3]):7000;
 mt19937 R(argc>4?stoi(argv[4]):428);
 Tape E(17);for(auto&s:E){int a,b,c;cin>>a>>b>>c>>s.w;s.f={(uint16_t)a,(uint16_t)b,(uint16_t)c};assert(nc(s));}
 auto H=expand(E);assert(all_of(H.begin(),H.end(),[](int a){return a<=1;}));
 reduce(E);assert(expand(E)==H);show(E,0);
 vector<Tape> seeds{E};Tape F=E;int r=E.size(),st=0;
 for(int k=1;k<=steps;k++){
  if(++st>lim){F=seeds[R()%seeds.size()];st=0;}
  bool add=F.size()<r+max_add&&(R()%25==0);
  bool ok=false;
  if(!add){
   vector<tuple<int,int,int>> candidates;
   for(int i=0;i<int(F.size());i++)for(int j=i+1;j<int(F.size());j++)for(int q=0;q<3;q++)
    if(F[i].f[q]==F[j].f[q])candidates.emplace_back(i,j,q);
   if(!candidates.empty()){
    auto [i,j,h]=candidates[R()%candidates.size()];flip(F,i,j,h,R);ok=true;
   }
  }
  if(!ok&&F.size()<r+max_add){
   for(int z=0;z<12&&!ok;z++){
    int i=R()%F.size(),j=R()%F.size(),h=R()%3;
    if(i==j||F[i].f[h]==F[j].f[h])continue;
    int a=1+R()%3;
    Atom G=F[i];G.f[h]=F[j].f[h];G.w=m[G.w][a];
    F[i].f[h]^=S[a][G.f[h]];
    assert(nv(F[i],h)&&G.w);
    F.push_back(G);
    flip(F,j,F.size()-1,h,R);ok=true;
   }
  }
  if(!ok){F=seeds[R()%seeds.size()];st=0;continue;}
  reduce(F);
  if(F.size()<r){
   r=F.size();assert(expand(F)==H);show(F,k);seeds.clear();seeds.push_back(F);st=0;if(r<=16)break;
  }else if(F.size()==r&&R()%139==0){
   if(seeds.size()<128)seeds.push_back(F);else seeds[R()%seeds.size()]=F;
  }
  if(k%100000==0)assert(expand(F)==H);
 }
 cerr<<"best "<<r<<" after bounded steps <= "<<steps<<endl;
}
