// Exact menu-cost dynamic program for direct input rows + arbitrarily encoded unequal B widths + per-row decoding.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;using U=uint64_t;using D=array<int,12>;struct Value{int cost;unsigned mask;int width;};
unordered_map<U,Value> memo;int M,S,P;int price[97][97][97];uint64_t evals=0;
U key(D a){sort(a.begin(),a.begin()+M);U id=0;for(int i=0;i<M;i++)id=id*(P+1)+a[i];return id;}
Value solve(D a){sort(a.begin(),a.begin()+M);U id=key(a);if(id==0)return {0,0,0};if(auto v=memo.find(id);v!=memo.end())return v->second;Value best{1000000000,0,0};
 unsigned alive=0;for(int i=0;i<M;i++)if(a[i])alive|=1u<<i;
 for(unsigned mask=alive;mask;mask=(mask-1)&alive){bool ok=true;int top=0;for(int i=0;i<M;i++)if(mask>>i&1){top=max(top,a[i]);if(i+1<M && a[i]==a[i+1] && !(mask>>(i+1)&1)){ok=false;break;}}if(!ok)continue;int x=__builtin_popcount(mask);
  for(int r=1;r<=top;r++){if(x==M&&r==P)continue;D b=a;for(int i=0;i<M;i++)if(mask>>i&1)b[i]=max(0,b[i]-r);int k=price[x][S][r]+solve(b).cost;evals++;if(k<best.cost)best={k,mask,r};}}
 return memo[id]=best;}
int main(int argc,char**argv){if(argc!=5)return 2;M=stoi(argv[1]);S=stoi(argv[2]);P=stoi(argv[3]);if(M>12||P>20||M<1||P<1)return 3;ifstream f(argv[4]);int a,b,c,z,id;while(f>>a>>b>>c>>z>>id){array<int,3>s={a,b,c};do{price[s[0]][s[1]][s[2]]=z;}while(next_permutation(s.begin(),s.end()));}
 D d{};fill(d.begin(),d.begin()+M,P);auto sol=solve(d);cout<<"{\"target\":["<<M<<','<<S<<','<<P<<"],\"whole_fee\":"<<price[M][S][P]<<",\"proper_weighted_min\":"<<sol.cost<<",\"states\":"<<memo.size()<<",\"transitions\":"<<evals<<",\"steps\":[";int i=0;while(key(d)){auto o=memo[key(d)];sort(d.begin(),d.begin()+M);if(i++)cout<<',';cout<<"["<<o.mask<<','<<o.width<<','<<price[__builtin_popcount(o.mask)][S][o.width]<<"]";if(!o.mask)return 4;for(int j=0;j<M;j++)if(o.mask>>j&1)d[j]=max(0,d[j]-o.width);}cout<<"]}\n";}
