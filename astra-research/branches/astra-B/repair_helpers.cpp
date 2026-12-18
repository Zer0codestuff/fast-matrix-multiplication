#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
using namespace std;
using B=__uint128_t;
B bit(int i){return (B)1<<i;}
struct Rule{int a,b,c;};
struct New {vector<Rule> in,out;};
int main(){
 int N,H,M,K,A;
 cin>>N>>H>>M>>K>>A;
 assert(N<120);
 vector<int> optional(H);B target=0;
 for(int&v:optional)cin>>v;
 for(int i=0,x;i<M;i++){cin>>x;target|=bit(x);}
 int r;cin>>r;vector<Rule> all(r);
 for(auto &t:all)cin>>t.a>>t.b>>t.c;
 vector<New> ext(K);
 for(auto &q:ext){
   int l,h;cin>>l>>h;q.in.resize(l);q.out.resize(h);
   for(auto &t:q.in)cin>>t.a>>t.b>>t.c;
   for(auto &t:q.out)cin>>t.a>>t.b>>t.c;
 }
 const B raw=(bit(A)-1),used=(bit(N)-1);
 vector<Rule> log;int combos=0,probes=0,candidateAttempts=0;
 auto close=[&](B use,B fixed,const vector<Rule>* supplement,vector<Rule>* trace) {
   for(;;){
     B prev=fixed;
     for(const auto&t:all)if((use&bit(t.c))&&!(fixed&bit(t.c))&&(fixed&bit(t.a))&&(fixed&bit(t.b))){
       fixed|=bit(t.c);if(trace)trace->push_back(t);
     }
     if(supplement)for(const auto&t:*supplement)if((use&bit(t.c))&&!(fixed&bit(t.c))&&(fixed&bit(t.a))&&(fixed&bit(t.b))){
       fixed|=bit(t.c);if(trace)trace->push_back(t);
     }
     if(prev==fixed || (fixed&target)==target)return fixed;
   }
 };
 auto finish=[&](B use,int add){
     vector<Rule> tr;
     if(add<0)close(use,raw,nullptr,&tr);
     else{
       B u=close(use,raw,nullptr,&tr);const New &q=ext[add];
       auto ok=find_if(q.in.begin(),q.in.end(),[&](Rule t){return (u&bit(t.a))&&(u&bit(t.b));});
       assert(ok!=q.in.end());tr.push_back(*ok);
       u=close(use,u|bit(N),&q.out,&tr);assert((u&target)==target);
     }
     cout<<"SOL "<<add<<" "<<tr.size()<<" "<<combos<<" "<<probes<<" "<<candidateAttempts<<"\n";
     for(auto&t:tr)cout<<t.a<<" "<<t.b<<" "<<t.c<<"\n";
 };
 for(int i=0;i<H;i++){
   B u=used^bit(optional[i]);
   auto v=close(u,raw,nullptr,nullptr);combos++;
   if((v&target)==target){finish(u,-1);return 0;}
 }
 for(int i=0;i<H;i++)for(int j=0;j<i;j++){
   B u=used^bit(optional[i])^bit(optional[j]);
   auto v=close(u,raw,nullptr,nullptr);combos++;
   if((v&target)==target){finish(u,-1);return 0;}
   for(int a=0;a<K;a++){
      const auto &q=ext[a];candidateAttempts++;
      bool produces=false;
      for(const auto &t:q.in)if((v&bit(t.a))&&(v&bit(t.b))){produces=true;break;}
      if(!produces)continue;
      bool helps=false;
      for(const auto &t:q.out)if((u&bit(t.c))&&!(v&bit(t.c))&&(v&bit(t.b))){helps=true;break;}
      if(!helps)continue;
      probes++;
      auto w=close(u,v|bit(N),&q.out,nullptr);
      if((w&target)==target){finish(u,a);return 0;}
   }
 }
 cout<<"NONE "<<combos<<" "<<probes<<" "<<candidateAttempts<<"\n";
}
