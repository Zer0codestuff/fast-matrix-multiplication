#include <cassert>
#include <cstdint>
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cmath>
using U=uint32_t;using V=uint64_t;using namespace std;
struct C{U mask;int rhs;double priority;};
long long comb(int n,int k){if(k<0||k>n)return 0;long long t=1;for(int z=1;z<=k;z++)t=t*(n-z+1)/z;return t;}
int pc(U t){return __builtin_popcount(t);}
using Bits=array<V,8>;
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);int N,L,F;if(!(cin>>N>>L>>F)||N!=23)return 2;vector<C>A(L);for(auto& x:A)cin>>x.mask>>x.rhs;const U full=(1U<<23)-1;
 while(F--){int d,e,stop;cin>>d>>e>>stop;int h=N-d;assert(h<=9||h==10);vector<U>choices;for(U m=0;m<(1U<<h);m++)if(pc(m)==e)choices.push_back(m);
   // At most C(10,5)=252 choices. Every qualifying choice maps into one exact bit position.
   assert(choices.size()<=512);vector<vector<Bits>> Z(1<<h,vector<Bits>(e+1));Bits active{};
   for(int t=0;t<(int)choices.size();t++)active[t>>6]|=V(1)<<(t&63);
   for(int m=0;m<(1<<h);m++)for(int k=0;k<=e;k++)for(int s=0;s<(int)choices.size();s++)if(pc(U(m)&choices[s])>=k)Z[m][k][s>>6]|=V(1)<<(s&63);
   auto B=A;for(auto& x:B){int k=pc(x.mask);x.priority=0;for(int b=0;b<=min(d,k);b++)if(max(0,x.rhs-2*b)>min(k-b,e))x.priority+=double(comb(k,b))*comb(N-k,d-b);}
   sort(B.begin(),B.end(),[](auto a,auto b){return a.priority!=b.priority?a.priority>b.priority:a.rhs>b.rhs;});
   uint64_t eval=0,skip=0,voids=0,nTest=0,found=0;U w0=0,w1=0;
   for(U H2=(1U<<d)-1;H2<=full;){
    ++eval;U rem=full^H2;Bits can=active;bool gone=false;int pos[10];U v=rem;int j=0;while(v){U k=v&-v;v-=k;pos[j++]=__builtin_ctz(k);}assert(j==h);
    for(auto x:B){++nTest;int k=x.rhs-2*pc(x.mask&H2);if(k<=0)continue;U y=x.mask&rem;if(k>e||k>pc(y)){gone=true;++skip;break;}U z=0;while(y){U q=y&-y;y-=q;z|=1U<<pc(rem&(q-1));}
     V p=0;auto &hit=Z[z][k];for(int i=0;i<8;i++){can[i]&=hit[i];p|=can[i];}if(!p){gone=true;++voids;break;}
    }
    if(!gone){for(int i=0;i<8;i++)if(can[i]){int t0=64*i+__builtin_ctzll(can[i]);U z=choices[t0];w0=H2;w1=0;for(int k=0;k<h;k++)if(z>>k&1)w1|=1U<<pos[k];break;}
     assert(pc(w0)==d&&pc(w1)==e&&!(w0&w1));for(auto x:A)assert(2*pc(w0&x.mask)+pc(w1&x.mask)>=x.rhs);
     for(auto q:can)found+=__builtin_popcountll(q);if(stop)break;
    }
    const U z=H2&-H2;const U y=H2+z;if(y>full)break;H2=y|(((H2^y)>>2)/z);
   }
   cout<<d<<' '<<e<<' '<<eval<<' '<<comb(N,d)<<' '<<skip<<' '<<voids<<' '<<nTest<<' '<<found<<' '<<w0<<' '<<w1<<'\n'<<flush;
 }
}
