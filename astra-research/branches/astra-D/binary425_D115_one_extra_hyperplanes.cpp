#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
struct E {array<U,33> p{};int r=0;
 void add(U u){while(u){int k=63-__builtin_clzll(u);if(!p[k]){p[k]=u;++r;return;}u^=p[k];}}
 U rem(U u) const {U v=0;while(u){int k=63-__builtin_clzll(u);if(p[k])u^=p[k];else{u^=U(1)<<k;v^=U(1)<<k;}}return v;}
};
struct Row {int a,b;U v;int q;};
struct Group {int id;vector<Row> R;};
int main(int argc,char **argv){
 ios::sync_with_stdio(false);int n,m,c;cin>>n>>m>>c;assert(n==20&&m<63);
 vector<U>X(n),V(m);vector<int>C(m);
 for(auto &x:X)cin>>x;
 for(int i=0;i<m;i++)cin>>V[i]>>C[i];
 vector<Group> G(c);for(auto &g:G){int s;cin>>g.id>>s;g.R.resize(s);for(auto &r:g.R)cin>>r.a>>r.b>>r.v>>r.q;}
 array<U,(1<<13)> all{};for(int f=0;f<(1<<13);f++)for(int i=0;i<m;i++)if(!__builtin_parity(unsigned(f&C[i])))all[f]|=U(1)<<i;
 array<U,21> freq{},scouted{};U tf=0,cand=0;auto t0=chrono::steady_clock::now();
 int lo=stoi(argv[1]),hi=stoi(argv[2]);int cap=argc>3?stoi(argv[3]):20;
 bool censusOnly=cap==0;
 for(int f=lo;f<hi;f++){
  U af=all[f];for(int g=f+1;g<(1<<13);g++){
   if((f^g)<g)continue;
   ++tf;U alive=af&all[g];int hk=__builtin_popcountll(alive),miss_hard=max(1,20-hk);
   if(!censusOnly&&(miss_hard>cap||G.empty()||miss_hard>=int(G[0].R.size()))){++freq[20];continue;}
   E A;while(alive){int z=__builtin_ctzll(alive);alive&=alive-1;A.add(V[z]);}
   E B=A;for(U u:X)B.add(u);int miss=B.r-A.r;
   assert(miss>0);++freq[miss];
   if(censusOnly||miss>cap)continue;
   for(const auto& H:G){
    if(int(H.R.size())<=miss)break;
    ++scouted[miss];
    array<int,4> count{};array<U,4> K{};
    for(int k=0;k<int(H.R.size());k++){int x=H.R[k].q;int z=__builtin_parity(unsigned(x&f))+2*__builtin_parity(unsigned(x&g));++count[z];K[z]|=U(1)<<k;}
    for(int z=0;z<4;z++){
     if(count[z]<=miss)continue;
     ++cand;auto D=A;U M=K[z];U anchor=H.R[__builtin_ctzll(M)].v;M&=M-1;
     while(M){int k=__builtin_ctzll(M);M&=M-1;D.add(H.R[k].v^anchor);}
     if(D.r-A.r<miss)continue;
     bool ok=true;for(U x:X)if(D.rem(x)){ok=false;break;}if(!ok)continue;
     assert(D.r<=31);
     cout<<"SUCCESS "<<f<<" "<<g<<" "<<H.id<<" "<<z<<" "<<D.r<<" "<<K[z]<<endl;
     cout<<"inside_mask "<<(all[f]&all[g])<<" outside_mask "<<K[z]<<endl;
     return 0;
    }
   }
  }
  if(f%128==0){cerr<<"f="<<f<<" h2="<<tf<<" exact_candidate_count="<<cand<<" t="<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;}
 }
 cout<<"NO_SUCH_EXTENSION "<<lo<<" "<<hi<<" charts "<<tf<<" candidates "<<cand<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<"\n";
 for(int i=1;i<=20;i++)cout<<i<<" "<<freq[i]<<" "<<scouted[i]<<"\n";
}
