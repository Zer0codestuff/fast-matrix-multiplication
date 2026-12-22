#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using K=array<uint32_t,4>;
struct Key{
 K k;
 uint32_t done;
 bool operator==(const Key&q)const{return k==q.k&&done==q.done;}
};
struct KH{
 size_t operator()(const Key&v) const{
   uint64_t x=v.done*0x9e3779b97f4a7c15ull;
   for(auto a:v.k)x=(x^a)*0x100000001b3ull;
   return x;
 }
};
int cap[4],support[6],first_shape,profile;
long long settings=0,nodes=0,local=0,countsupport=0,double_prune=0;
long long setting_budget=0,node_budget=0;
array<array<uint32_t,64>,32> opt;
array<uint32_t,32> sol{};
unordered_set<uint64_t> seen;
unordered_set<Key,KH> memo;
int pc(uint32_t m){return __builtin_popcount(m);}
int low(uint32_t m){return __builtin_ctz(m);}
bool timedout=false;
bool dfs(K a,uint32_t done){
    ++nodes;
    if(node_budget&&nodes>node_budget){timedout=true;return false;}
    if(done==~0u)return true;
    if(memo.size()<100000 && !memo.insert({a,done}).second)return false;
    int xbest=-1,minbest=65;
    uint32_t poss[64];
    int budget[4];for(int i=0;i<4;i++)budget[i]=cap[i]-pc(a[i]);
    array<array<uint32_t,32>,4> need{};array<int,4> count{};
    for(uint32_t todo=~done;todo;todo&=todo-1){
        int t=low(todo),val=0;
        uint32_t next[64];uint32_t masks[4]={};
        for(auto u:opt[t]){
            int k=0;
            while(k<4&&(budget[k]>0||(a[k]>>(u>>(k*5)&31)&1)))++k;
            if(k==4){
                next[val++]=u;
                for(int i=0;i<4;++i)masks[i]|=1u<<(u>>(i*5)&31);
                if(val>=minbest)break;
            }
        }
        if(!val)return false;
        // Exact full option scan only when val < old minbest. Otherwise
        // masks are merely truncated and cannot justify the need bound.
        if(val<minbest){
            for(int i=0;i<4;++i)if(!(masks[i]&a[i]))need[i][count[i]++]=masks[i];
            minbest=val;xbest=t;copy(next,next+val,poss);
        }
    }
    for(int i=0;i<4;++i)if(count[i]>budget[i]){
        sort(need[i].begin(),need[i].begin()+count[i],[](auto x,auto y){return pc(x)<pc(y);});
        uint32_t u=0;int num=0;
        for(int j=0;j<count[i];++j)if(!(u&need[i][j])){
            u|=need[i][j];if(++num>budget[i]){double_prune++;return false;}
        }
    }
    assert(xbest>0);
    auto reuse=[&](uint32_t v){int q=0;for(int i=0;i<4;i++)q+=a[i]>>(v>>(i*5)&31)&1;return q;};
    sort(poss,poss+minbest,[&](auto u,auto v){return reuse(u)>reuse(v);});
    for(int j=0;j<minbest;j++){
        auto u=poss[j];K n=a;
        for(int i=0;i<4;i++)n[i]|=1u<<(u>>(i*5)&31);
        sol[xbest]=u;
        if(dfs(n,done|(1u<<xbest)))return true;
        if(timedout)return false;
    }
    return false;
}
bool assign(){
    ++settings;
    uint32_t S[3]={first_shape==1?23u:15u,1,1};
    for(int i=0;i<6;i++)S[1+i/3]|=1u<<support[i];
    uint64_t key=uint64_t(S[1])|(uint64_t(S[2])<<32);
    if(!seen.insert(key).second)return false;
    ++local;
    // The full all-4 case proved any plane role impossible, no plane bases.
    if(profile==0&&(support[0]^support[1]^support[2])==0)return false;
    if(profile==0&&(support[3]^support[4]^support[5])==0)return false;
    if(setting_budget && countsupport>=setting_budget){timedout=true;return false;}
    ++countsupport;
    int X[3][4]={{0,1,2,first_shape==1?4:3},
                  {0,support[0],support[1],support[2]},
                  {0,support[3],support[4],support[5]}};
    for(int t=1;t<32;t++){
      int i=0;
      for(int x:X[0])for(int y:X[1])for(int z:X[2])
        opt[t][i++]=(t^x^y)|((t^x^z)<<5)|((t^y^z)<<10)|((x^y^z)<<15);
    }
    memo.clear();
    if(!dfs({1,1,1,1},1))return false;
    cerr<<"SAT normalized bank triples: "<<S[0]<<" "<<S[1]<<" "<<S[2]<<"\n";
    for(int t=1;t<32;t++)cerr<<t<<" "<<sol[t]<<"\n";
    return true;
}
bool normalize(int i,int rank){
    if(i==6)return assign();
    const int lim=1<<rank;
    for(int x=1;x<(lim+(rank<5));x++){
        bool valid=true;
        for(int j=(i/3)*3;j<i;j++)if(support[j]==x){valid=false;break;}
        if(!valid)continue;
        support[i]=x;
        if(normalize(i+1,rank+(x==lim)))return true;
        if(timedout)return false;
    }
    return false;
}
int main(int argc,char**argv){
    if(argc>1)profile=atoi(argv[1]);
    if(argc>2)first_shape=atoi(argv[2]);else first_shape=1;
    if(argc>3)setting_budget=atoll(argv[3]);
    if(argc>4)node_budget=atoll(argv[4]);
    const int profiles[8][4]={{4,4,4,4},{4,4,4,5},{4,4,4,6},{4,4,4,7},
    {4,4,5,5},{4,4,5,6},{4,5,5,5},{5,5,5,4}};
    assert(0<=profile&&profile<8);
    assert(first_shape==0||first_shape==1);
    copy(profiles[profile],profiles[profile]+4,cap);
    if(profile==0&&first_shape==0){
      cout<<"All-4 with a plane role excluded analytically; no scan.\n";return 0;
    }
    auto yes=normalize(0,first_shape?3:2);
    cout<<"profile "<<profile<<" shape "<<first_shape<<" result "<<(yes?"SAT":timedout?"bounded-incomplete":"exact-unsat")
        <<" raw "<<settings<<" normalized "<<local<<" tried "<<countsupport<<" nodes "<<nodes<<" need-prunes "<<double_prune<<"\n";
}
