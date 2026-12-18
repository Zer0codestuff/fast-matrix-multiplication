#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <fstream>
#include <set>
#include <unordered_map>
using namespace std;
using u=__uint128_t;
using T=array<int,3>;
struct Mat{
 array<u,121>B{};array<int,121>K{};int dim=0;
 int top(u x){uint64_t y=x>>64;return y?127-__builtin_clzll(y):63-__builtin_clzll(uint64_t(x));}
 bool add(u x,int v=0){while(x){int k=top(x);if(B[k]){x^=B[k];v^=K[k];}else{B[k]=x;K[k]=v;++dim;return true;}}return false;}
 u rem(u x){for(int k=120;k>=0;k--)if(B[k]&&(x>>k&1))x^=B[k];return x;}
 vector<u> basis(){vector<u>C;for(auto u:B)if(u)C.push_back(u);return C;}
};
u ab(int a,int b){u r=0;while(a){int j=__builtin_ctz(a);a&=a-1;r|=u(b)<<(11*j);}return r;}
u tr(u x){u r=0;for(int i=0;i<11;i++)for(int j=0;j<11;j++)if(x>>(11*i+j)&1)r|=u(1)<<(11*j+i);return r;}
int rank2(u x){
 int a=0,b=0,c=0;
 while(x){int r=x&2047;x>>=11;if(!r||r==a||r==b||r==c)continue;if(!a)a=r;else if(!b){b=r;c=a^b;}else return 3;}
 return a?b?2:1:0;
}
template<class F> void split(u D,int r,F put){
 if(r==1){
  int a=0,b=0;for(int j=0;j<11;j++){int t=(D>>(11*j))&2047;if(t){assert(!b||t==b);b=t;a|=1<<j;}}
  for(int j=1;j<2048;j++){if(j<(j^a) && j!=a)put(ab(j,b),ab(j^a,b));if(j<(j^b) && j!=b)put(ab(a,j),ab(a,j^b));}
 }else{
  assert(r==2);D=tr(D);int a=0,b=0;
  for(int j=0;j<11;j++){int t=(D>>(11*j))&2047;if(t&&!a)a=t;else if(t!=0&&t!=a){b=t;break;}}
  assert(a&&b);int v[3]={a,b,a^b},row[3]={};
  for(int j=0;j<11;j++){int t=(D>>(11*j))&2047;if(!t)continue;int i=t==a?0:t==b?1:2;assert(v[i]==t);row[i]|=1<<j;}
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)put(ab(v[i],row[i]^row[3-i-j]),ab(v[j],row[j]^row[3-i-j]));
 }
}
vector<T>Z;
int step(vector<int>&L,int goal){
 array<int,3>d{};int m=0;
 for(int j=0;j<3;j++){Mat C;for(int i:L)C.add(Z[i][j]);d[j]=C.dim;if(d[j]>goal)return 1;if(d[j]>d[m])m=j;}
 if(d[m]<goal-2)return 0;
 int a=(m+1)%3,b=(m+2)%3;Mat W;u Q[11]={};
 for(int i:L){int k=Z[i][m];auto f=ab(Z[i][a],Z[i][b]);while(k){int j=__builtin_ctz(k);k&=k-1;Q[j]^=f;}}
 for(u x:Q)W.add(x);
 assert(W.dim==d[m]);vector<u>P{0},one,two;for(u x:W.basis()){int l=P.size();for(int i=0;i<l;i++)P.push_back(P[i]^x);}
 Mat S;for(int i=1;i<int(P.size());i++){
  int t=rank2(P[i]);if(t==1){one.push_back(P[i]);S.add(P[i]);}else if(t==2)two.push_back(P[i]);
 }
 if(S.dim==W.dim)return -1;
 if(W.dim==goal)return 2;
 const bool slack2=W.dim+2==goal;
 if(!slack2 && S.dim+int(one.size()+two.size())+1<goal)return 3;
 struct Hash {size_t operator()(u v)const {return uint64_t(v)^((v>>64)*11400714819323198485ull);}};
 unordered_map<u,vector<u>,Hash>B;
 vector<pair<int,u>>piv;
 for(int j=120;j>=0;j--)if(W.B[j])piv.push_back({j,W.B[j]});
 auto rem=[&](u q){for(auto [j,w]:piv)if(q>>j&1)q^=w;return q;};
 auto put=[&](u x,u y){u q=rem(x);if(q){auto& V=B[q];V.push_back(x);V.push_back(y);}};
 for(u D:one)split(D,1,put);for(u D:two)split(D,2,put);
 vector<pair<u,vector<u>*>>H;vector<int>delta;
 for(auto &[q,V]:B){auto U=S;for(auto t:V)U.add(t);if(U.dim>=W.dim+1)return -2;H.emplace_back(q,&V);delta.push_back(U.dim-S.dim);}
 if(!slack2)return 3;
 vector<pair<int,int>>order;for(int i=0;i<int(H.size());i++)order.push_back({delta[i],i});
 sort(order.begin(),order.end(),greater<pair<int,int>>());
 auto HH=H;auto DD=delta;
 for(int i=0;i<int(H.size());i++){H[i]=HH[order[i].second];delta[i]=DD[order[i].second];}
 unordered_map<u,int,Hash>K;for(int i=0;i<int(H.size());i++)K[H[i].first]=i;
 unordered_map<u,u,Hash>singleton;
 auto get_one=[&](u q){auto it=singleton.find(q);if(it!=singleton.end())return it->second;u ans=0;for(auto p:P)if(rank2(q^p)==1){ans=q^p;break;}singleton[q]=ans;return ans;};
 for(int i=0;i<int(H.size())&&S.dim+3*delta[i]>=goal;i++)for(int j=i+1;j<int(H.size())&&S.dim+delta[i]+2*delta[j]>=goal;j++){
  u v=H[i].first^H[j].first;auto it=K.find(v);int t=it==K.end()?-1:it->second;
  if(t>=0&&t<j)continue;
  if(S.dim+delta[i]+delta[j]+(t>=0?delta[t]:1)<goal)continue;
  auto E=S;for(auto x:*H[i].second)E.add(x);for(auto x:*H[j].second)E.add(x);
  if(t>=0)for(auto x:*H[t].second)E.add(x);else E.add(get_one(v));
  if(E.dim==goal)return -3;
 }
 for(int i=0;i<int(H.size());i++){
  if(S.dim+delta[i]+2<goal)continue;
  auto E=S;for(auto a:*H[i].second)E.add(a);u v=H[i].first;
  for(u p:P){u y=p^v;int r=rank2(y);assert(r>0);if(r>2)continue;
   bool pos=false;
   split(y,r,[&](u a,u b){
    if(pos)return;u q=rem(a),s=q^v;if(!q||!s||K.count(q)||K.count(s))return;
    auto J=E;J.add(a);J.add(b);if(J.dim==goal)pos=true;
   });
   if(pos)return -3;
  }
 }
 if(S.dim+3>=goal)return 0;
 return 4;
}

int main(int argc,char**argv){
 int seed=argc>1?stoi(argv[1]):0,cap=argc>2?stoi(argv[2]):8,lo=argc>3?stoi(argv[3]):0;
 int n;for(int i=0;i<=seed;i++){assert(cin>>n);assert(n==22);Z.resize(n);for(auto&t:Z)for(auto &u:t)cin>>u;}
 for(int m=0;m<3;m++){Mat A;for(auto t:Z)A.add(ab(t[(m+1)%3],t[(m+2)%3]));assert(A.dim==22);}
 set<int>only;
 if(argc>4){ifstream f(argv[4]);assert(f);string x;while(f>>x){if(x=="left"){int r,p;f>>r>>p;only.insert(p);}else getline(f,x);}}
 for(int r=lo;r<=cap;r++){
  array<long long,5>C{};
  for(int p=0;p<(1<<17);p++)if(__builtin_popcount(p)==r&&(argc<=4||only.count(p))){
   vector<int>L{17,18,19,20,21};for(int j=0;j<17;j++)if(p>>j&1)L.push_back(j);
   int t=step(L,r+4);
   if(t<0){cout<<"FOUND candidate r "<<r<<" mask "<<p<<" code "<<t<<"\n";return 0;}
   C[t]++;
   if(!t)cout<<"left "<<r<<" "<<p<<"\n";
  }
  cout<<"summary "<<r<<" left "<<C[0]<<" flatten "<<C[1]<<" exact-tight "<<C[2]<<" exact-slack1 "<<C[3]<<" exact-slack2 "<<C[4]<<"\n";cout.flush();
 }
}
