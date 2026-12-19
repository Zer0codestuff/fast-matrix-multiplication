#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using P=uint64_t;
struct Form{array<int,7> row{};int support=0;};
int main(int argc,char**argv){int maxmiss=argc>1?stoi(argv[1]):1;
 ifstream f("raw313.txt");int n;f>>n;vector<Form>w(n);map<int,int> common;
 for(auto&v:w){for(int k=0;k<9;k++)for(int i=0;i<7;i++){int x;f>>x;if(x%2){v.row[i]|=1<<k;v.support|=1<<i;}}if(__builtin_popcount(v.support)==1)common[v.row[__builtin_ctz(v.support)]]=0;}
 if(common.size()>64)return 10;
 int idx=0;for(auto& kv:common)kv.second=idx++;
 const P all=(P(1)<<idx)-1;array<P,7> rows{};array<P,512> hit{};
 for(auto&v:w)if(__builtin_popcount(v.support)==1){int i=__builtin_ctz(v.support);rows[i]|=P(1)<<common.at(v.row[i]);}
 for(int b=1;b<512;b++)for(auto [q,i]:common)if(__builtin_parity(b&q))hit[b]|=P(1)<<i;
 vector<vector<int>> VV(512,vector<int>(n));for(int b=1;b<512;b++)for(int i=0;i<n;i++)for(int j=0;j<7;j++)VV[b][i]|=__builtin_parity(w[i].row[j]&b)<<j;
 // bad[projection][left][block] contains original W whose checksum bit is zero.
 vector<vector<array<P,5>>>bad(512,vector<array<P,5>>(128));
 for(int b=1;b<512;b++)for(int a=1;a<128;a++)for(int i=0;i<n;i++)if(!__builtin_parity(a&VV[b][i]))bad[b][a][i/64]|=P(1)<<(i%64);
 long long nt=0,passed=0,na=0,tried=0;
 for(int b0=1;b0<512;b0++){if(b0%64==0)cerr<<"b0="<<b0<<" right triples "<<nt<<" pass "<<passed<<" unpruned completions "<<na<<" checked "<<tried<<endl;
 for(int b1=b0;b1<512;b1++){P duo=hit[b0]|hit[b1];
 for(int b2=b1;b2<512;b2++){
  nt++;if(__builtin_popcountll(all&~(duo|hit[b2]))>maxmiss)continue;passed++;
  array<P,8> possible{0,hit[b0],hit[b1],duo,hit[b2],hit[b0]|hit[b2],hit[b1]|hit[b2],all};
  array<vector<int>,7> dom;long long nn=1;
  for(int j=0;j<7;j++){for(int c=0;c<8;c++)if(__builtin_popcountll(rows[j]&~possible[c])<=maxmiss)dom[j].push_back(c);nn*=dom[j].size();}na+=nn;
  // Enumerate the seven left-coordinate assignments. Test each W as soon
  // as every row appearing in that W has been assigned.
  array<int,7> order{0,1,2,3,4,5,6};stable_sort(order.begin(),order.end(),[&](int a,int b){return dom[a].size()<dom[b].size();});
  array<int,7> prefix{};for(int j=0;j<7;j++)prefix[j]=(j?prefix[j-1]:0)|(1<<order[j]);
  array<vector<int>,7> finished;for(int z=0;z<n;z++){int d=0;while(w[z].support&~prefix[d])d++;finished[d].push_back(z);}
  auto dfs=[&](auto&self,int depth,int a0,int a1,int a2,int missing)->bool{
   if(depth==7){tried++;if(!a0||!a1||!a2)return false;cout<<a0<<" "<<b0<<"\n"<<a1<<" "<<b1<<"\n"<<a2<<" "<<b2<<"\n";return true;}
   int bit=1<<order[depth];for(int c:dom[order[depth]]){int x=a0+((c&1)?bit:0),y=a1+((c&2)?bit:0),z=a2+((c&4)?bit:0);int lost=missing;
    for(int q:finished[depth])if(!(__builtin_parity(x&VV[b0][q])|__builtin_parity(y&VV[b1][q])|__builtin_parity(z&VV[b2][q]))){if(++lost>maxmiss)break;}
    if(lost<=maxmiss&&self(self,depth+1,x,y,z,lost))return true;
   }return false;};
  if(dfs(dfs,0,0,0,0,0))return 0;
 }}}
 cerr<<"EXHAUSTED right triples="<<nt<<" unary survivors="<<passed<<" left completions before pruning="<<na<<" full survivors="<<tried<<endl;return 1;
}
