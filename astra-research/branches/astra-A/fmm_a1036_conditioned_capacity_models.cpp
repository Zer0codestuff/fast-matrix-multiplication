#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
struct H{size_t operator()(const array<uint64_t,2>&x)const{return hash<uint64_t>()(x[0]^((x[1]<<13)|(x[1]>>51)));}};
using K=array<uint64_t,2>;
int N,C,S;
struct Cut{unsigned mask;int rank;};
vector<Cut>cuts;
vector<vector<pair<int,int>>> clauses;
unordered_set<K,H> seen;
uint64_t nodes;
bool exhausted;
chrono::steady_clock::time_point deadline;
int budget=16;
array<int,20> counter;
uint64_t countfill(int v,int d){
    uint64_t q=1;for(int j=1;j<=d;j++)q=q*(v+j-1)/j;return q;
}
bool visit(array<int,20>&x,int room);
bool fills(array<int,20>&x,int room,unsigned J,int d){
    if(!J) return d!=0||visit(x,room);
    int h=__builtin_ctz(J);J&=J-1;
    if(!J){x[h]+=d;bool ok=visit(x,room);x[h]-=d;return ok;}
    for(int j=0;j<=d;++j){x[h]+=j;bool ok=fills(x,room,J,d-j);x[h]-=j;if(!ok)return false;}
    return true;
}
bool visit(array<int,20>&x,int room){
    K key{0,0};for(int i=0;i<N;i++)key[i/12]|=(uint64_t(x[i])<<((i%12)*5));
    if(!seen.insert(key).second)return true;
    ++nodes;if(nodes>=5000000 || (nodes%4096==0 && chrono::steady_clock::now()>=deadline)){exhausted=true;return false;}
    vector<int> cap(C,0);
    vector<tuple<uint64_t,unsigned,int>> singles;
    for(int j=0;j<C;++j){
        auto J=cuts[j].mask;
        for(unsigned I=J;I;I&=I-1)cap[j]+=x[__builtin_ctz(I)];
    }
    for(auto &c:clauses)if(c.size()==1){
        auto [j,r]=c[0];auto J=cuts[j].mask;
        int d=max(0,r-cap[j]);if(!d)continue;
        if(!J||d>room)return true;
        singles.emplace_back(countfill(__builtin_popcount(J),d),J,d);
    }
    sort(singles.begin(),singles.end());
    unsigned J0=0;int b=0;
    for(auto[f,J,d]:singles)if(!(J0&J)){J0|=J;b+=d;if(b>room)return true;}
    vector<pair<unsigned,int>> choice;
    uint64_t best=1000000000;
    if(!singles.empty()){auto[f,J,d]=singles[0];best=f;choice.emplace_back(J,d);}
    for(auto&cl:clauses){
        if(cl.size()==1)continue;
        uint64_t u=0;bool satisfied=false;
        for(auto [j,r]:cl){
            int d=r-cap[j];
            if(d<=0){satisfied=true;break;}
            if(d<=room)u+=countfill(__builtin_popcount(cuts[j].mask),d);
        }
        if(satisfied)continue;
        if(!u)return true;
        if(u>=best)continue;
        best=u;choice.clear();
        for(auto [j,r]:cl){int d=r-cap[j];if(d<=room)choice.emplace_back(cuts[j].mask,d);}
    }
    if(choice.empty()){counter=x;counter[0]+=room;return false;}
    for(auto [J,d]:choice)if(!fills(x,room-d,J,d))return false;
    return true;
}
int main(int argc,char**argv){
    if(argc>1)budget=atoi(argv[1]);
    int models=argc>2?atoi(argv[2]):1;
    deadline=chrono::steady_clock::now()+chrono::seconds(70);
    int tests,axis;cin>>tests;
    for(int t=0;t<tests;++t){
        cin>>N>>S;array<int,5> lab;for(auto&i:lab)cin>>i;axis=1;
        cuts.clear();clauses.resize(S);
        for(auto&c:clauses){
            int n;cin>>n;c.resize(n);
            for(auto&[j,r]:c){
                unsigned mask;cin>>mask>>r;
                auto p=find_if(cuts.begin(),cuts.end(),[&](const Cut &x){return x.mask==mask;});
                if(p==cuts.end()){j=cuts.size();cuts.push_back({mask,0});}
                else j=p-cuts.begin();
            }
        }
        C=cuts.size();if(N>20)return 2;
        for(int p=0;p<models;++p){
            seen.clear();nodes=0;exhausted=false;array<int,20>x{};
            bool ok=visit(x,budget);
            cout<<t<<" axis "<<axis<<" helpers ";for(auto i:lab)cout<<i<<" ";
            cout<<(ok?"closed":(exhausted?"limit":"countermodel"))<<" "<<nodes;
            if(ok||exhausted){cout<<endl;break;}
            cout<<" cap ";for(int j=0;j<N;++j)cout<<counter[j]<<" ";cout<<endl;
            vector<pair<int,int>> cn;
            for(int j=0;j<N;++j){
                unsigned mask=1u<<j;
                auto p=find_if(cuts.begin(),cuts.end(),[&](const Cut &x){return x.mask==mask;});
                int id0;
                if(p==cuts.end()){id0=cuts.size();cuts.push_back({mask,0});}
                else id0=p-cuts.begin();
                cn.emplace_back(id0,counter[j]+1);
            }
            clauses.push_back(cn);C=cuts.size();
        }
    }
}
