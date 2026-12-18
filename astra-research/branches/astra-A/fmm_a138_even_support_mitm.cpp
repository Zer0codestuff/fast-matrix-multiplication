#include <array>
#include <vector>
#include <chrono>
#include <iostream>
#include <unordered_set>
#include <cstdint>
#include <algorithm>
#include <stdexcept>
using Z=uint64_t;
std::vector<Z> L,T;
std::array<std::vector<Z>,64> B;
std::array<std::unordered_set<Z>,9> seen;
std::unordered_set<Z> H;
Z calls=0,probes=0,maxprobe=0;
int ms=0;
std::chrono::steady_clock::time_point t;
int ago(){return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-t).count();}
std::vector<Z> answer;
bool dfs(Z s,int d){
    ++calls;
    if((calls%16384)==0&&(probes>maxprobe||ago()>ms))throw std::runtime_error("budget");
    if(!s)return true;
    if(!d)return false;
    if(H.count(s)){answer.push_back(s);return true;}
    if(d==1)return false;
    if(d==2){
        ++probes;
        if(!std::binary_search(T.begin(),T.end(),s))return false;
        for(Z a:L)if(H.count(a^s)){answer.push_back(a);answer.push_back(a^s);return true;}
        throw std::runtime_error("mitm mismatch");
    }
    if(seen[d].count(s))return false;
    int j=-1,n=1000000;Z mask=s;
    while(mask){int k=__builtin_ctzll(mask);mask&=mask-1;
        if(int(B[k].size())<n){j=k;n=B[k].size();}}
    for(Z a:B[j])if(dfs(s^a,d-1)){answer.push_back(a);return true;}
    if(seen[d].size()<1000000)seen[d].insert(s);
    return false;
}
int main(int argc,char**argv){
   if(argc!=4)return 2;
   int dp=std::atoi(argv[1]);ms=std::atoi(argv[2]);maxprobe=std::stoull(argv[3]);
   int n;Z s;std::cin>>n>>s;
   for(int i=0;i<n;i++){Z u;std::cin>>u;if(u&&H.insert(u).second)L.push_back(u);}
   if(!s||dp>8||dp<1||L.size()>8500)return 3;
   for(Z p:L)for(Z u=p;u;u&=u-1){int j=__builtin_ctzll(u);B[j].push_back(p);}
   t=std::chrono::steady_clock::now();
   T.reserve(L.size()*(L.size()-1)/2);
   for(size_t i=0;i<L.size();i++)for(size_t j=0;j<i;j++)T.push_back(L[i]^L[j]);
   std::sort(T.begin(),T.end());T.erase(std::unique(T.begin(),T.end()),T.end());
   std::cout<<"pairs "<<T.size()<<" "<<ago()<<"\n";
   int best=1;
   for(int d=1;d<=dp;d++){
      try{
        Z c0=calls,p0=probes;
        if(dfs(s,d)){
           Z q=0;for(auto u:answer)q^=u;
           if(q!=s)return 4;
           std::cout<<"sat "<<d<<" "<<calls-c0<<" "<<probes-p0<<"\n";
           for(auto u:answer)std::cout<<u<<" ";std::cout<<"\n";break;
        }
        else{best=d+1;std::cout<<"unsat "<<d<<" "<<calls-c0<<" "<<probes-p0<<"\n";}
      }catch(const std::exception&e){std::cout<<"timeout "<<d<<" "<<calls<<" "<<probes<<"\n";break;}
   }
   std::cout<<"lower "<<best<<" "<<ago()<<"\n";
}
