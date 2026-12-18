#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using B=__uint128_t;
B bit(int i){return (B)1<<i;}
struct R{int a,b,c;B gives=0,requires_=0;};
struct H{vector<R> in,out;};
int main(){
 int N,K,T,M,A;cin>>N>>K>>T>>M>>A;assert(N<120);
 vector<int> optional(K);for(auto& i:optional)cin>>i;B target=0;
 for(int x,j=0;j<T;j++){cin>>x;target|=bit(x);}
 auto read=[](R& x){cin>>x.a>>x.b>>x.c;x.gives=bit(x.c);x.requires_=bit(x.a)|bit(x.b);};
 int S;cin>>S;vector<R> old(S);for(auto& x:old)read(x);
 vector<H> extra(M);
 for(auto& q:extra){int a,b;cin>>a>>b;q.in.resize(a);q.out.resize(b);for(auto& x:q.in)read(x);for(auto& x:q.out)read(x);}
 B raw=bit(A)-1,all=bit(N)-1;
 auto lookup=[&](B use,B fixed,int first,int second,vector<R>* trace){
  for(;;){
   B old0=fixed;
   for(auto&t:old)if((t.gives&use)&&!(t.gives&fixed)&&((t.requires_&fixed)==t.requires_)){
     fixed|=t.gives;if(trace)trace->push_back(t);
   }
   for(int a:{0,1}){
     int id=a?second:first;if(id<0)continue;
     for(auto&t:extra[id].out){
       if(!(t.gives&use)||(t.gives&fixed))continue;
       B need=t.requires_ ^ (a?(bit(N)|bit(N+1)):0);
       if((need&fixed)==need){
         fixed|=t.gives;
         if(trace)trace->push_back({t.a+(a&&t.a==N),t.b+(a&&t.b==N),t.c});
       }
     }
   }
   if(old0==fixed||(fixed&target)==target)return fixed;
  }
 };
 auto canmake=[&](B u,int x){
  return any_of(extra[x].in.begin(),extra[x].in.end(),[&](R q){return (q.requires_&u)==q.requires_;});
 };
 auto helps=[&](B use,B u,int x){
  return any_of(extra[x].out.begin(),extra[x].out.end(),[&](R q){return (q.gives&use)&&!(q.gives&u)&&((q.requires_&(u|bit(N)))==q.requires_);});
 };
 long long cuts=0,tries1=0,tries2=0;
 for(int i=0;i<K;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
   B U=all^bit(optional[i])^bit(optional[j])^bit(optional[k]);B p=lookup(U,raw,-1,-1,nullptr);cuts++;
   for(int x=0;x<M;x++){
     if(!canmake(p,x)||!helps(U,p,x))continue;
     B q=lookup(U,p|bit(N),x,-1,nullptr);tries1++;
     for(int y=0;y<M;y++)if(y!=x&&canmake(q,y)&&helps(U,q,y)){
       B v=lookup(U,q|bit(N+1),x,y,nullptr);tries2++;
       if((v&target)!=target)continue;
       vector<R> tr;assert(lookup(U,raw,-1,-1,&tr)==p);
       auto add=[&](B z,int i,int label){for(auto t:extra[i].in)if((t.requires_&z)==t.requires_){tr.push_back({t.a,t.b,label});return;}assert(0);};
       add(p,x,N);assert(lookup(U,p|bit(N),x,-1,&tr)==q);add(q,y,N+1);assert(lookup(U,q|bit(N+1),x,y,&tr)==v);
       cout<<"SOL "<<x<<' '<<y<<' '<<cuts<<' '<<tries1<<' '<<tries2<<'\n';
       for(auto t:tr)cout<<t.a<<' '<<t.b<<' '<<t.c<<'\n';return 0;
     }
   }
 }
 cout<<"NONE "<<cuts<<' '<<tries1<<' '<<tries2<<'\n';
}
