#include "binary425_D455_one_double_triangle_exact.cpp"
using T3=array<U,3>;
using TS=array<Physical,3>;
using Key=array<array<U,20>,3>;
Key canon(const TS&T){Key K{};for(int c=0;c<3;c++)for(int k=0;k<20;k++)if(T[c].E[k]){U z=T[c].E[k];for(int j=k-1;j>=0;j--)if(z>>j&1)z^=K[c][j];K[c][k]=z;}return K;}
vector<T3> reps(int d){
 set<T3>A;for(U u=1;u<(1u<<d);u++)for(U v=1;v<(1u<<d);v++)if(v!=u)for(U w=1;w<(1u<<d);w++)if(w!=u&&w!=v&&w!=(u^v))A.insert({u,v,w});
 vector<array<U,5>>G;if(d==4){for(U a=8;a<16;a++)G.push_back({1,2,4,a,0});}else{for(U a=8;a<32;a++)for(U b=8;b<32;b++)if((a>>3)!=(b>>3))G.push_back({1,2,4,a,b});}
 vector<T3>B;
 while(!A.empty()){
  const auto k=*A.begin();B.push_back(k);
  for(const auto&g:G){T3 q{};for(int i=0;i<3;i++)for(U x=k[i];x;x&=x-1)q[i]^=g[__builtin_ctz(x)];A.erase(q);}
 }
 return B;
}
struct C423{
 uint64_t tests=0,pre=0,charts=0,finished=0,pad=0;
 map<int,uint64_t>H;
 Solve455 G;
 set<Key>seen;
 bool lift(TS L,Physical E,Alg&O){
  if(!seen.insert(canon(L)).second)return false;
  if(L[2].B.size()==7){++finished;return G.probe(L,O);}
  Physical P;for(int c=0;c<3;c++)for(U x:L[c].B)P.insert(x);
  vector<U>tested;
  for(auto q:universe){U z=L[2].rem(q.x);if(!z||!P.rem(q.x)||find(tested.begin(),tested.end(),z)!=tested.end())continue;
   tested.push_back(z);++pad;auto V=L;auto F=P;assert(V[2].insert(q.x)&&F.insert(q.x));if(lift(V,F,O))return true;
  }
  return false;
 }
 bool chart(T3 a,T3 b,int shape,int goal,Alg&O){
  ++charts;
  TS L;Physical P;
  for(int j=0;j<3;j++){U w=1u<<j,x=pm(w,w),y=pm(a[j],b[j]);if(!P.insert(x)||!P.insert(y))return false;L[0].insert(x);L[1].insert(y);}
  vector<U>Z;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++){
   if(i==2&&j==2)continue;
   if((shape==0&&i==2&&j==1)||(shape==1&&i==1&&j==2)||(shape==2&&i==1&&j==1))continue;
   U u=1u<<i,v=1u<<i;if(u==a[j]||v==b[j])return false;
   U z=pm(u^a[j],v^b[j]);if(L[2].insert(z)&&!P.insert(z))return false;
   Z.push_back(pm(u,b[j]));
  }
  assert(Z.size()==7);++pre;
  for(auto z:Z)if(!P.insert(z))return false;
  ++H[L[2].B.size()];
  if(int(L[2].B.size())>=goal)return lift(L,P,O);
  return false;
 }
};
int main(int argc,char**argv){
 const int goal=stoi(argv[1]);
 for(U a=1;a<16;a++)for(U b=1;b<32;b++)universe.push_back({a,b,pm(a,b)});
 auto A=reps(4),B=reps(5);assert(A.size()==462&&B.size()==511);
 C423 S;Alg O;
 for(auto a:A)for(auto b:B)for(int mode=0;mode<3;mode++)if(S.chart(a,b,mode,goal,O)){
  cout<<"EXACT_SUCCESS_TERMS "<<O.size()<<endl;for(auto u:O)cout<<u[0]<<' '<<u[1]<<' '<<u[2]<<'\n';return 0;
 }
 cout<<"SUMMARY charts "<<S.charts<<" direct geometry "<<S.pre<<" complete palettes "<<S.finished<<" exact pads "<<S.pad<<" sign checks "<<S.G.signs<<" mixture "<<S.G.pass<<" basis7 "<<S.G.pre<<" exact "<<S.G.full<<endl;
 for(auto [k,v]:S.H)cout<<"third actual rank "<<k<<" frequency "<<v<<endl;
}
