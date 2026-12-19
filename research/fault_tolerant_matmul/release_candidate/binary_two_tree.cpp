#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using P=uint64_t;
struct Cand{P code;int lies;};
struct Node{int z=-1,u=-1;P query=0,answer=0;};
struct Choice{int value,id;P tag;};
int power(int h){return 1<<h;}
int wt(int lies,int h){return lies==0?1:lies==1?1+h:1+h+h*(h-1)/2;}
P probe(int a,int b){P k=0;for(int j=0;j<9;j++)if((b>>j)&1)k|=P(a)<<(7*j);return k;}
int par(P x){return __builtin_parityll(x);}
int main(int argc,char**argv){
 if(argc!=7){cerr<<"cases prefix prefix_len depth seed output\n";return 2;}
 ifstream in(argv[1]);int n;in>>n;vector<pair<P,int>> corrections(n);
 for(auto&[m,c]:corrections)in>>m>>c;
 ifstream pf(argv[2]);vector<P> prefix;for(int a,b;pf>>a>>b;)prefix.push_back(probe(a,b));
 int h0=stoi(argv[3]),full=stoi(argv[4]);int tail=full-h0;mt19937 rng(stoi(argv[5]));
 vector<P> probes;for(int b=1;b<512;b++)for(int a=1;a<128;a++)probes.push_back(probe(a,b));
 shuffle(probes.begin(),probes.end(),rng);
 for(int j=0;j<63;j++)probes.insert(probes.begin(),P(1)<<j);
 vector<vector<Cand>> initial(power(h0));vector<int> single_prefix(power(h0));vector<P> collides(power(h0));
 for(auto [m,c]:corrections){
   int v=0;for(int j=0;j<h0;j++)v|=par(prefix[j]&m)<<j;
   int lies=2-c;initial[v].push_back({m,lies});if(c==1){single_prefix[v]++;collides[v]^=m;}
   if(lies)for(int j=0;j<h0;j++)initial[v^(1<<j)].push_back({m,lies-1});
   if(lies==2)for(int j=0;j<h0;j++)for(int k=j+1;k<h0;k++)initial[v^(1<<j)^(1<<k)].push_back({m,0});
 }
 vector<Node> nodes;
 auto leaf=[&](P x){int id=nodes.size();nodes.push_back(Node{-1,-1,0,x});return id;};
 vector<int> roots(power(h0),-1);
 long long visits=0,back=0;
 auto solve=[&](auto &self,const vector<Cand>&items,int h,int forced,int stage,P split)->int{
   visits++;
   if(items.size()<2&&forced>=int(prefix.size()))return leaf(items.empty()?0:items[0].code);
   if(!h)return -1;
   int w=0;for(auto x:items)w+=wt(x.lies,h);
   if(w>power(h))return -1;
   auto tryrow=[&](P m){if(split&&!par(m&split))return -1;
     array<vector<Cand>,2> ss;int ways[2]{};
     for(auto x:items){int v=par(x.code&m);ss[v].push_back(x);ways[v]+=wt(x.lies,h-1);if(x.lies){--x.lies;ss[v^1].push_back(x);ways[v^1]+=wt(x.lies,h-1);}}
     if(max(ways[0],ways[1])>power(h-1))return -1;
     int place=nodes.size();
     int rz=self(self,ss[0],h-1,forced<int(prefix.size())?forced+1:prefix.size(),stage,0);if(rz<0){nodes.resize(place);return -1;}
     int ru=self(self,ss[1],h-1,prefix.size(),stage,0);if(ru<0){nodes.resize(place);return -1;}
     int ids=nodes.size();nodes.push_back(Node{rz,ru,m,0});return ids;
   };
   if(forced<int(prefix.size()))return tryrow(prefix[forced]);
   if(h==1){
     for(P p:probes){int z=tryrow(p);if(z>=0)return z;}
     return -1;
   }
   int l=stage==0?1200:(stage==1?12800:int(probes.size()));
   int count=stage==0?12:(stage==1?35:100);
   vector<Choice> options;int maxw=power(h-1);int dst=w/2;P fingerprint;
   for(int t=0;t<l;t++){
      int i=t;P mask=probes[i];if(split&&!par(mask&split))continue;int u=0;fingerprint=0x9e3779b97f4a7c15ULL;
      for(auto x:items){int b=par(mask&x.code);fingerprint=(fingerprint^P(b))*0x100000001b3ULL;
        if(!b)u+=wt(x.lies,h-1);else if(x.lies)u+=wt(x.lies-1,h-1);}
      int v=max(u,w-u);if(v>maxw)continue;
      auto it=find_if(options.begin(),options.end(),[&](auto c){return c.tag==fingerprint;});if(it!=options.end())continue;
      options.push_back({v,i,fingerprint});
      if(v==dst+(w&1)&&h>=3&&int(options.size())>=count)break;
   }
   sort(options.begin(),options.end(),[](auto a,auto b){return tie(a.value,a.id)<tie(b.value,b.id);});
   for(int j=0;j<min(count,int(options.size()));j++){int z=tryrow(probes[options[j].id]);if(z>=0)return z;back++;}
   return -1;
 };
 int maxstate=0,maxw=0;
 for(int h=0;h<int(initial.size());h++){
    int w=0;for(auto v:initial[h])w+=wt(v.lies,tail);maxw=max(maxw,w);maxstate=max(maxstate,int(initial[h].size()));
    if(w>power(tail)){cout<<"OVERWEIGHT "<<h<<" "<<w<<" / "<<power(tail)<<endl;return 3;}
 }
 vector<int> states(initial.size());iota(states.begin(),states.end(),0);
 sort(states.begin(),states.end(),[&](auto a,auto b){return initial[a].size()>initial[b].size();});
 for(int j:states){int n=nodes.size();for(int stage=0;stage<3;stage++){
    roots[j]=solve(solve,initial[j],tail,j==0?h0:prefix.size(),stage,(h0==10&&single_prefix[j]==2)?collides[j]:0);
    if(roots[j]>=0)break;nodes.resize(n);
 }
 if(roots[j]<0){cout<<"FAILED "<<j<<" candidates "<<initial[j].size()<<" visited "<<visits<<" backtracks "<<back<<endl;return 4;}
 }
 ofstream fo(argv[6]);fo<<h0<<" "<<full<<" "<<nodes.size()<<" "<<prefix.size()<<"\n";
 for(P x:prefix)fo<<x<<" ";fo<<"\n";
 for(int x:roots)fo<<x<<" ";fo<<"\n";
 for(const auto &q:nodes)fo<<q.query<<" "<<q.z<<" "<<q.u<<" "<<q.answer<<"\n";
 cout<<"OK initial "<<h0<<" max "<<full<<" states "<<states.size()<<" max_candidates "<<maxstate<<" capacity "<<maxw<<" nodes "<<nodes.size()<<" visits "<<visits<<" backtracks "<<back<<endl;
}
