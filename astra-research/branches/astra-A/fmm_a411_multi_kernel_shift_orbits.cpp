#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <cstdint>
#include <chrono>
#include <random>
using U=uint64_t;
struct E{
 std::array<U,64>b{};U mask=0;int r=0;
 U red(U x)const{for(U t=x&mask;t;t=x&mask)x^=b[63-__builtin_clzll(t)];return x;}
 bool add(U x){x=red(x);if(!x)return false;int j=63-__builtin_clzll(x);b[j]=x;mask|=U(1)<<j;++r;return true;}
 U solve(U x)const{for(U w=mask;w;w&=w-1){int j=__builtin_ctzll(w);if(__builtin_popcountll(b[j]&x)&1)x^=U(1)<<j;}return x;}
};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
int par(int x){return __builtin_popcount(x)&1;}
using Colour=std::array<uint16_t,7>;
struct Space{std::array<U,14>S{};std::array<Colour,128>co{};std::vector<Colour>key;int task=0,cls=0;};
using Colors=std::array<Colour,128>;
void vec_colour(Colors&co,std::vector<U>const&T,U z0){
 for(U x0:T){U x=x0^z0;
   std::array<int,7>J{};
   int rank=0;
   for(int j=0;j<8;j++){
     int y=0;
     for(int k=0;k<7;k++)y|=((x>>(8*k+j))&1)<<k;
     while(y){int h=31-__builtin_clz(y);if(!J[h]){J[h]=y;++rank;break;}y^=J[h];}
   }
   if(!rank||rank==7)continue;
   std::array<int,128>S{};int n=1;
   for(int j:J)if(j){for(int i=0;i<n;i++)S[n+i]=S[i]^j;n*=2;}
   for(int i=1;i<n;i++)++co[S[i]][rank];
 }
}
std::vector<std::array<int,128>> maps(Space const&A,Space const&B,int cap){
 std::array<std::vector<int>,128>cand;std::vector<int>ord;
 for(int i=1;i<128;i++){for(int j=1;j<128;j++)if(A.co[i]==B.co[j])cand[i].push_back(j);ord.push_back(i);}
 std::sort(ord.begin(),ord.end(),[&](int a,int b){return cand[a].size()<cand[b].size();});
 E X;std::vector<int>b;
 for(int a:ord)if(X.add(a))b.push_back(a);
 std::vector<std::array<int,128>>S;std::array<int,128>table{};std::vector<int>v{0};std::array<bool,128>used{};used[0]=true;
 auto dfs=[&](auto const& self,int h)->void{
    if((int)S.size()>=cap)return;
    if(h==7){S.push_back(table);return;}
    int a=b[h];for(int c:cand[a]){
       if(used[c])continue;
       bool flag=true;
       for(int x:v)if(A.co[x^a]!=B.co[table[x]^c]){flag=false;break;}
       if(!flag)continue;
       int n=v.size();for(int p=0;p<n;p++){int x=v[p];table[x^a]=table[x]^c;used[table[x^a]]=true;v.push_back(x^a);}
       self(self,h+1);
       for(int j=n;j<2*n;j++)used[table[v[j]]]=false;v.resize(n);
    }
 };
 dfs(dfs,0);return S;
}
bool solve(Space const&A,Space const&B,std::array<int,128>const&P,U &V){
 E T;for(U x:B.S)T.add(x);std::array<std::array<U,8>,128>R{};std::array<int,128>done{};
 E Q;
 for(U x:A.S){
    std::array<U,56>E0{};
    for(int i=0;i<8;i++){
       int u=0;for(int j=0;j<7;j++)u|=((x>>(j*8+i))&1)<<j;u=P[u];if(!u)continue;
       if(!done[u]){done[u]=1;for(int j=0;j<8;j++)R[u][j]=T.red(flat(u,1<<j,8));}
       for(int j=0;j<8;j++)for(U s=R[u][j];s;s&=s-1)E0[__builtin_ctzll(s)]^=U(1)<<(i*8+j);
    }
    for(U x:E0)Q.add(x);
 }
 int d=64-Q.r;if(!d)return false;
 std::vector<U>Q0;for(U x=~Q.mask;x;x&=x-1)Q0.push_back(Q.solve(x&-x));
 U lim=d<=13?(U(1)<<d):2048;std::mt19937_64 g(0x41533230);
 for(U z=1;z<lim;z++){
    U v=0,t=d<=13?z:g()&((U(1)<<d)-1);for(;t;t&=t-1)v^=Q0[__builtin_ctzll(t)];
    E Q;for(int i=0;i<8;i++)Q.add((v>>(i*8))&255);if(Q.r<8)continue;V=v;return true;
 }
 return false;
}
int main(int argc,char**argv){
 int n,nk;std::cin>>n>>nk;std::vector<Space>S(n);std::vector<std::array<U,4>>centres(n);auto t0=std::chrono::steady_clock::now();
 double cap=argc>=2?std::stod(argv[1]):100;auto time=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();};int capP=argc>=3?std::stoi(argv[2]):64;
 std::vector<std::vector<U>>Kernel(nk);std::vector<std::unordered_map<U,int>>count(nk);std::vector<std::unordered_map<U,Colors>>cache(nk);
 for(int l=0;l<nk;l++){
    Kernel[l].push_back(0);
    for(int j=0;j<12;j++){U w;std::cin>>w;int n0=Kernel[l].size();for(int i=0;i<n0;i++)Kernel[l].push_back(Kernel[l][i]^w);}
 }
 for(int i=0;i<n;i++){auto &v=S[i];std::cin>>v.task>>v.cls;for(auto&u:v.S)std::cin>>u;for(auto&z:centres[i]){std::cin>>z;count[v.task][z]++;}}
 std::map<std::vector<Colour>,std::vector<int>>G;int total=0;
 for(int i=0;i<n;i++){
   if(i%128==0&&time()>cap*.70)break;
   auto &v=S[i];int t=v.task;
   for(U q:centres[i]){
      if(count[t][q]==1){vec_colour(v.co,Kernel[t],q);continue;}
      auto e=cache[t].find(q);
      if(e==cache[t].end()){Colors u{};vec_colour(u,Kernel[t],q);e=cache[t].emplace(q,std::move(u)).first;}
      for(int k=1;k<128;k++)for(int l=1;l<7;l++)v.co[k][l]+=e->second[k][l];
   }
   v.key.assign(v.co.begin()+1,v.co.end());std::sort(v.key.begin(),v.key.end());G[v.key].push_back(i);++total;
 }
 std::cout<<"profiles "<<total<<" of "<<n<<" cache "<<cache[0].size()<<" "<<cache[1].size()<<"\n";
 std::map<unsigned,int>C;for(auto &h:G)C[h.second.size()]++;
 std::cout<<"colour_groups "<<G.size()<<" seconds "<<time()<<"\n";for(auto z:C)std::cout<<"hist "<<z.first<<" "<<z.second<<"\n";
 int group=0,links=0,examined=0,eq=0;bool complete=(total==n);
 for(auto const&h:G){
    ++group;
    std::vector<int>rep;
    for(int i:h.second){
       if(time()>cap){complete=false;break;}
       bool same=false;
       for(int j:rep){
          ++examined;auto P=maps(S[i],S[j],capP);if(P.empty())continue;++eq;
          bool has=false;for(auto const&p:P){U v=0;if(!solve(S[i],S[j],p,v))continue;
            ++links;has=true;same=true;std::cout<<"iso "<<S[i].task<<" "<<S[i].cls<<" "<<S[j].task<<" "<<S[j].cls<<" "<<v;
            for(int k=0;k<7;k++)std::cout<<" "<<p[1<<k];std::cout<<"\n";break;}
          if(has)break;
       }
       if(!same){rep.push_back(i);std::cout<<"rep "<<group<<" "<<S[i].task<<" "<<S[i].cls<<"\n";}
    }
    if(!complete)break;
 }
 std::cout<<"DONE "<<complete<<" "<<group<<" "<<examined<<" "<<eq<<" "<<links<<" seconds "<<time()<<"\n";
}
