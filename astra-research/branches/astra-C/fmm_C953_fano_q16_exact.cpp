#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_set>
using namespace std;
using K=std::array<uint16_t,4>;
int cap[4],bases[3],support[6],owner[6],start[3],tot;
long long settings=0,nodes=0,local=0;
array<vector<uint16_t>,16> opt;
array<uint16_t,16> sol{};
unordered_set<uint64_t> seen;
// Four bank masks, packed as state. Cache subproblem tests only w/ fixed role
// supports and a fixed allowed t set. A state may arise with different done bits,
// so key each mask together with done-set by retaining an indexed pair.
struct Key {uint64_t m; uint16_t done; bool operator==(const Key&q)const{return m==q.m&&done==q.done;}};
struct KH{size_t operator()(const Key&v) const{return v.m^(0x9e3779b97f4a7c15ULL*(v.done+1));}};
unordered_set<Key,KH> memo;
int pc(uint16_t m){return __builtin_popcount(m);}
uint64_t pack(const K&a){return uint64_t(a[0])|(uint64_t(a[1])<<16)|(uint64_t(a[2])<<32)|(uint64_t(a[3])<<48);}
bool dfs(K a,uint16_t done) {
    ++nodes;
    if(done==65535)return true;
    #ifndef NO_MEMO
    if(memo.size()<200000 && !memo.insert({pack(a),done}).second)return false;
    #endif
    int xbest=-1,minbest=100;
    uint16_t poss[64];
    int budget[4]; for(int i=0;i<4;i++)budget[i]=cap[i]-pc(a[i]);
    for(int t=1;t<16;t++)if(!(done>>t&1)){
        uint16_t next[64];int val=0;
        for(auto u:opt[t]){
            int k=0;
            while(k<4&&(budget[k]>0||(a[k]>>(u>>(k*4)&15)&1)))++k;
            if(k==4){next[val++]=u;if(val>=minbest)break;}
        }
        if(val==0)return false;
        if(val<minbest){minbest=val;xbest=t;copy(next,next+val,poss);}
    }
    assert(xbest>0);
    // Trying candidates with most already available values first can find a
    // counterexample early; exact misses still enumerate all viable points.
    auto reuse=[&](uint16_t u){int q=0;for(int i=0;i<4;i++)q+=a[i]>>(u>>(i*4)&15)&1;return q;};
    sort(poss,poss+minbest,[&](auto u,auto v){return reuse(u)>reuse(v);});
    for(int j=0;j<minbest;j++){
        auto u=poss[j];K n=a;
        for(int i=0;i<4;i++)n[i]|=1<<(u>>(i*4)&15);
        sol[xbest]=u;
        if(dfs(n,done|(1<<xbest)))return true;
    }
    return false;
}
bool assign(){
    ++settings;
    // Eliminate duplicate orderings of the same three normalized sets.
    int S[3]={1,1,1};
    for(int i=0;i<tot;i++)S[owner[i]]|=1<<support[i];
    uint64_t key=uint64_t(S[0])|(uint64_t(S[1])<<16)|(uint64_t(S[2])<<32);
    if(!seen.insert(key).second)return false;
    ++local;
    for(int t=1;t<16;t++){
        opt[t].clear();
        for(int x=0;x<16;x++)if(S[0]>>x&1)
        for(int y=0;y<16;y++)if(S[1]>>y&1)
        for(int z=0;z<16;z++)if(S[2]>>z&1)
            opt[t].push_back((t^x^y)|((t^x^z)<<4)|((t^y^z)<<8)|((x^y^z)<<12));
    }
    memo.clear();
    if(!dfs({1,1,1,1},1))return false;
    cerr<<"SAT normalized bank triples: "<<S[0]<<" "<<S[1]<<" "<<S[2]<<"\n";
    for(int t=1;t<16;t++)cerr<<t<<" "<<sol[t]<<"\n";
    return true;
}
bool normalize(int i,int rank){
    if(i==tot)return assign();
    const int lim=1<<rank;
    for(int x=1;x<(lim+(rank<4));x++){
        bool valid=true;
        for(int j=start[owner[i]];j<i;j++)if(support[j]==x){valid=false;break;}
        if(!valid)continue;
        support[i]=x;
        if(normalize(i+1,rank+(x==lim)))return true;
    }
    return false;
}
int main(){
    int s[7],index=0;
    while(cin>>s[0]){
        ++index;
        for(int i=1;i<7;i++)cin>>s[i];
        bases[0]=s[0];bases[1]=s[1];bases[2]=s[3];
        cap[0]=s[2];cap[1]=s[4];cap[2]=s[5];cap[3]=s[6];
        tot=0;
        for(int i=0;i<3;i++){
            start[i]=tot;
            for(int j=1;j<bases[i];j++)owner[tot++]=i;
        }
        assert(tot<=6);
        long long old=nodes;
        seen.clear();local=0;
        if(normalize(0,0)){cout<<"SAT profile "<<index<<"\n";return 1;}
        cout<<"unsat profile "<<index<<" settings "<<local<<" nodes "<<nodes-old<<endl;
    }
    if(index!=138)return 2;
    cout<<"TOTAL profiles "<<index<<" ordered settings "<<settings<<" nodes "<<nodes<<endl;
}
