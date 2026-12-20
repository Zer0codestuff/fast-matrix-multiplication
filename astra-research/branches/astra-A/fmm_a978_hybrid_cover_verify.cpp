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
vector<vector<int>> clauses;
unordered_set<K,H> seen;
uint64_t nodes;
bool exhausted;
chrono::steady_clock::time_point deadline;
int budget=17;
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
    array<int,700>def{},cap{};
    vector<tuple<uint64_t,unsigned,int>> singles;
    for(int j=0;j<C;++j){
        auto J=cuts[j].mask;
        for(unsigned I=J;I;I&=I-1)cap[j]+=x[__builtin_ctz(I)];
        int d=max(0,cuts[j].rank-1-cap[j]);def[j]=d;
        if(!d)continue;
        if(d>room)return true;
        singles.emplace_back(countfill(__builtin_popcount(J),d),J,d);
    }
    sort(singles.begin(),singles.end());
    unsigned J0=0;int b=0;
    for(auto[f,J,d]:singles)if(!(J0&J)){J0|=J;b+=d;if(b>room)return true;}
    vector<pair<unsigned,int>> choice;
    uint64_t best=1000000000;
    if(!singles.empty()){auto[f,J,d]=singles[0];best=f;choice.emplace_back(J,d);}
    for(auto&cl:clauses){
        uint64_t u=0;bool satisfied=false;
        for(auto j:cl){
            int d=cuts[j].rank-cap[j];
            if(d<=0){satisfied=true;break;}
            if(d<=room)u+=countfill(__builtin_popcount(cuts[j].mask),d);
        }
        if(satisfied)continue;
        if(!u)return true;
        if(u>=best)continue;
        best=u;choice.clear();
        for(auto j:cl){int d=cuts[j].rank-cap[j];if(d<=room)choice.emplace_back(cuts[j].mask,d);}
    }
    if(choice.empty())return false;
    for(auto [J,d]:choice)if(!fills(x,room-d,J,d))return false;
    return true;
}
int main(){
    deadline=chrono::steady_clock::now()+chrono::seconds(70);
    int tests,axis;cin>>tests;
    for(int t=0;t<tests;++t){
        cin>>axis>>N>>C>>S;array<int,5> lab;for(auto&i:lab)cin>>i;
        cuts.resize(C);for(auto&c:cuts)cin>>c.mask>>c.rank;
        clauses.resize(S);for(auto&c:clauses){int n;cin>>n;c.resize(n);for(int &j:c)cin>>j;}
        if(N>20||C>700)return 2;
        seen.clear();nodes=0;exhausted=false;array<int,20>x{};
        bool ok=visit(x,budget);
        cout<<t<<" axis "<<axis<<" helpers ";for(auto i:lab)cout<<i<<" ";
        cout<<(ok?"closed":(exhausted?"limit":"countermodel"))<<" "<<nodes<<endl;
    }
}
