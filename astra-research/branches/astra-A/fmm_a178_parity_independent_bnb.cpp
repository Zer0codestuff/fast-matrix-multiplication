#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <chrono>
#include <cstdint>
using U=uint64_t;
using Mask=std::array<U,4>;
struct Row{Mask m;int b;};
std::vector<Row>T;int N,Left;uint64_t nodes=0,dead=0,packprune=0,leaves=0;bool cap=false;Mask win{};
std::chrono::steady_clock::time_point end;
inline bool any(const Mask&a){return a[0]|a[1]|a[2]|a[3];}
inline Mask inter(const Mask&a,const Mask&b){return {a[0]&b[0],a[1]&b[1],a[2]&b[2],a[3]&b[3]};}
inline Mask join(const Mask&a,const Mask&b){return {a[0]|b[0],a[1]|b[1],a[2]|b[2],a[3]|b[3]};}
inline int count(const Mask&a){return __builtin_popcountll(a[0])+__builtin_popcountll(a[1])+__builtin_popcountll(a[2])+__builtin_popcountll(a[3]);}
inline int parity(const Mask&a,const Mask&b){return __builtin_parityll((a[0]&b[0])^(a[1]&b[1])^(a[2]&b[2])^(a[3]&b[3]));}
bool rec(Mask avail,Mask sel,int k){
    ++nodes;if((nodes&4095)==0&&std::chrono::steady_clock::now()>=end){cap=true;return false;}
    Mask used{},pick{};int best=10000,lb=0,unsat=0;
    for(auto &r:T){
       if(parity(r.m,sel)==r.b)continue;
       ++unsat;if(!k){++dead;return false;}
       Mask m=inter(r.m,avail);int s=count(m);
       if(!s){++dead;return false;}
       if(s<best){best=s;pick=m;}
       if(!any(inter(m,used))){used=join(used,m);if(++lb>k){++packprune;return false;}}
    }
    if(!unsat){++leaves;win=sel;return true;}
    std::array<int,256> J{};std::array<int,256> V{};int cnt=0;
    for(int q=0;q<4;q++){
       U x=pick[q];while(x){int j=__builtin_ctzll(x);x^=U(1)<<j;J[cnt++]=64*q+j;}
    }
    // When the branching check is wide, visit columns satisfying most currently odd short rows first.
    if(best>=4){
       for(auto&r:T){int b=parity(r.m,sel)!=r.b?1:-1;int s=count(inter(r.m,avail));if(s>15)continue;
          for(int p=0;p<cnt;p++){int j=J[p];if((r.m[j/64]>>(j%64))&1)V[j]+=b*(16-s);}
       }
       std::stable_sort(J.begin(),J.begin()+cnt,[&](int a,int b){return V[a]>V[b];});
    }
    for(int h=0;h<cnt;h++){
        int j=J[h];U m=U(1)<<(j%64);int q=j/64;
        avail[q]^=m;Mask ns=sel;ns[q]|=m;
        if(rec(avail,ns,k-1))return true;if(cap)return false;
        // Subsequent branches forbid every earlier candidate from the same odd row.
    }
    return false;
}
int main(){
 int m,k,sec;if(!(std::cin>>N>>m>>k>>sec)||N>256||N<1||m<1||sec>150)return 2;
 T.resize(m);for(auto&r:T)std::cin>>r.m[0]>>r.m[1]>>r.m[2]>>r.m[3]>>r.b;
 std::stable_sort(T.begin(),T.end(),[](auto&a,auto&b){return count(a.m)<count(b.m);});
 Mask A{};for(int j=0;j<N;j++)A[j/64]|=U(1)<<(j%64);
 end=std::chrono::steady_clock::now()+std::chrono::seconds(sec);
 bool ok=rec(A,{},k);std::cout<<(ok?"SAT":cap?"UNKNOWN":"UNSAT")<<" "<<nodes<<" "<<dead<<" "<<packprune<<" "<<leaves<<"\n";
 if(ok){for(int j=0;j<N;j++)if((win[j/64]>>(j%64))&1)std::cout<<j<<" ";std::cout<<"\n";}
}
