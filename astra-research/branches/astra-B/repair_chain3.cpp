#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
using namespace std;
using I=__int128_t;using B=__uint128_t;using U=uint64_t;
B bit(int i){return B(1)<<i;}
struct V{I lo=0,hi=0;bool operator==(V z)const{return lo==z.lo&&hi==z.hi;}};
V operator+(V a,V b){return {a.lo+b.lo,a.hi+b.hi};}V operator-(V a,V b){return {a.lo-b.lo,a.hi-b.hi};}
V operator-(V a){return {-a.lo,-a.hi};}V twice(V a){return {a.lo*2,a.hi*2};}V half(V a){assert(a.lo%2==0&&a.hi%2==0);return {a.lo/2,a.hi/2};}
bool bad(V a){return a.hi<0||(a.hi==0&&a.lo<0);}V positive(V a){return bad(a)?-a:a;}
U mix(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
struct Hash{size_t operator()(V z)const{return mix(U(z.lo)^mix(U(z.hi)))^mix(U(B(z.lo)>>64)+17)^mix(U(B(z.hi)>>64)+71);}};
struct R{int a,b,z,k,s;B need;};
// k=0 means sum, 1 difference, 2 doubling, 3 halving, all followed by sign s.
R rule(int a,int b,int z,int k,V v){return {a,b,z,k,bad(v)?-1:1,bit(a)|bit(b)};}
using Builds=unordered_map<V,R,Hash>;
struct Bridge{V v;R r;};
int N,A;
vector<V> vals;unordered_map<V,int,Hash> old;
vector<R> orig;
int find(V h){auto q=old.find(positive(h));return q==old.end()?-1:q->second;}
template<class F> void forms(int a,V x,int b,V y,F f){
 if(a==b){f(twice(x),2);f(half(x),3);}else{f(x+y,0);f(x-y,1);}
}
vector<R> out_rules(V h,int id,V h1={},int prev=-1){
 vector<R> R0;
 auto eval=[&](int a,V x,int b,V y){
   forms(a,x,b,y,[&](V z,int k){int i=find(z);if(i>=A)R0.push_back(rule(a,b,i,k,z));});
 };
 eval(id,h,id,h);
 for(int j=0;j<N;j++)eval(id,h,j,vals[j]);
 if(prev>=0)eval(id,h,prev,h1);
 return R0;
}
B closure(B use,B seen,const vector<R>* p=nullptr,const vector<R>* q=nullptr,vector<R>* trace=nullptr){
 for(;;){
   B old0=seen;
   auto pass=[&](const vector<R>&v){for(const auto&t:v)if((use&bit(t.z))&&!(seen&bit(t.z))&&(t.need&seen)==t.need){seen|=bit(t.z);if(trace)trace->push_back(t);}};
   pass(orig);if(p)pass(*p);if(q)pass(*q);
   if(old0==seen)return seen;
 }
}
vector<int> present(B q){vector<int> L;for(int i=0;i<N;i++)if(q&bit(i))L.push_back(i);return L;}
void assemble(Builds& W,const vector<int>&L,int h1id=-1,V h1={}){
 auto put=[&](int a,V x,int b,V y){forms(a,x,b,y,[&](V z,int k){V h=positive(z);if(h==V{}||old.count(h)||h1id>=0&&h==h1)return;W.emplace(h,rule(a,b,N+(h1id>=0),k,z));});};
 for(int i=0;i<L.size();i++){
   int a=L[i];for(int j=0;j<=i;j++){int b=L[j];put(a,vals[a],b,vals[b]);}
   if(h1id>=0)put(h1id,h1,a,vals[a]);
 }
 if(h1id>=0)put(h1id,h1,h1id,h1);
}
bool reaches(B use,B fixed,const vector<R>& R0){
 return any_of(R0.begin(),R0.end(),[&](const R&t){return (use&bit(t.z))&&!(fixed&bit(t.z))&&(t.need&fixed)==t.need;});
}
void target_inputs(unordered_set<V,Hash>& S,int g,const vector<int>& avail,V h1={},bool extra=false){
 V x=vals[g];auto add=[&](V h){h=positive(h);if(!(h==V{})&&!old.count(h)&&(!extra||!(h==h1)))S.insert(h);};
 add(twice(x));add(half(x));
 for(int i:avail){add(x+vals[i]);add(x-vals[i]);}
 if(extra){add(x+h1);add(x-h1);}
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int M,K;cin>>N>>A>>M>>K;assert(N<120&&A==16);
 int start=argc>1?atoi(argv[1]):0,limit=argc>2?atoi(argv[2]):999999;
 vector<int> optional(M);for(int&x:optional)cin>>x;
 B target=0;for(int i=0,x;i<K;i++){cin>>x;target|=bit(x);}
 vals.resize(N);
 for(int i=0;i<N;i++){
   for(int j=0;j<16;j++){int c;cin>>c;assert(c%8==0&&abs(c)<=256);I z=I(c)*(I(1)<<(14*(j%8)));if(j<8)vals[i].lo+=z;else vals[i].hi+=z;}
   assert(vals[i]!=V{}&&!bad(vals[i])&&old.emplace(vals[i],i).second);
 }
 for(int i=0;i<N;i++)for(int j=0;j<=i;j++)forms(i,vals[i],j,vals[j],[&](V z,int k){int d=find(z);if(d>=A&&d!=i&&d!=j)orig.push_back(rule(i,j,d,k,z));});
 unordered_map<V,vector<R>,Hash> routines; // fast existing connection table for first candidates
 B mask=(bit(N)-1),raw=bit(A)-1;
 long long tried1=0,tried2=0,combined=0,tries_neither=0,where=-1,got=0;
 auto dump=[&](B use, B p, const R* a,V h1,const vector<R>* r1, B q,const R* b, V h2,const vector<R>* r2){
   vector<R> code;assert(closure(use,raw,nullptr,nullptr,&code)==p);
   if(a){code.push_back(*a);assert(closure(use,p|bit(N),r1,nullptr,&code)==q);}
   if(b){code.push_back(*b);assert((closure(use,q|bit(N+1),r1,r2,&code)&target)==target);}
   else assert(((a?q:p)&target)==target);
   cout<<"SOL "<<where<<' '<<code.size()<<' '<<(a!=nullptr)+(b!=nullptr)<<'\n';
   for(auto t:code)cout<<t.a<<' '<<t.b<<' '<<t.z<<' '<<t.k<<' '<<t.s<<'\n';
 };
 for(int a=0;a<M;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
    where++;if(where<start)continue;if(got==limit)goto final;
    B use=mask^bit(optional[a])^bit(optional[b])^bit(optional[c]);B r0=closure(use,raw);got++;
    if((r0&target)==target){dump(use,r0,nullptr,{},nullptr,r0,nullptr,{},nullptr);return 0;}
    auto L0=present(r0);Builds first;first.reserve(6000);assemble(first,L0);
    vector<Bridge> nohelp;
    for(auto&[h,u]:first){
       auto s=routines.find(h);
       if(s==routines.end())s=routines.emplace(h,out_rules(h,N)).first;
       const auto &R0=s->second;
       if(!reaches(use,r0|bit(N),R0)){nohelp.push_back({h,u});continue;}
       tried1++;B r1=closure(use,r0|bit(N),&R0);
       if((r1&target)==target){dump(use,r0,&u,h,&R0,r1,nullptr,{},nullptr);return 0;}
       auto L1=present(r1);Builds next;next.reserve(6000);assemble(next,L1,N,h);
       unordered_set<V,Hash> needs;needs.reserve(6000);
       for(int g=A;g<N;g++)if((use&bit(g))&&!(r1&bit(g)))target_inputs(needs,g,L1,h,true);
       for(V v:needs){
           auto z=next.find(v);if(z==next.end())continue;
           auto R1=out_rules(v,N+1,h,N);tried2++;
           if((closure(use,r1|bit(N+1),&R0,&R1)&target)==target){dump(use,r0,&u,h,&R0,r1,&z->second,v,&R1);return 0;}
       }
    }
    // Search cases in which helper 1 cannot individually unlock an old signal.
    auto missing=present(use&~r0);unordered_set<V,Hash> sole;sole.reserve(6000);
    for(int g:missing)target_inputs(sole,g,L0);
    for(auto&h:nohelp){
       vector<R> R0;auto q=routines.find(h.v);if(q!=routines.end())R0=q->second;
       auto try_both=[&](V v,R z,bool dual){
           if(v==h.v||v==V{}||old.count(v))return false;
           auto R1=out_rules(v,N+1,h.v,N);if(dual)combined++;else tries_neither++;
           if((closure(use,r0|bit(N)|bit(N+1),&R0,&R1)&target)!=target)return false;
           dump(use,r0,&h.r,h.v,&R0,r0|bit(N),&z,v,&R1);return true;
       };
       // Chain h1 -> h2; h2 suffices to unlock a missing signal with a formerly available old operand.
       for(int j:L0){
          for(int k:{0,1}){
             V v=k==0?h.v+vals[j]:h.v-vals[j];
             if(sole.count(positive(v))&&try_both(positive(v),rule(N,j,N+1,k,v),false))return 0;
          }
       }
       for(int k:{2,3}){
          V v=k==2?twice(h.v):half(h.v);
          if(sole.count(positive(v))&&try_both(positive(v),rule(N,N,N+1,k,v),false))return 0;
       }
       // A first newly attainable old signal needs both new helpers, g = +/-h1 +/-h2.
       for(int g:missing)for(int sgn:{-1,1}){
          V v=positive(vals[g]+(sgn>0?h.v:-h.v));
          if(v==h.v||v==V{}||old.count(v))continue;
          auto q2=first.find(v);
          if(q2!=first.end()){
             R z=q2->second;z.z=N+1;if(try_both(v,z,true))return 0;continue;
          }
          V a0=v+h.v,b0=v-h.v;int u=find(a0),w=find(b0);
          if(u>=0&&(r0&bit(u))){V f=h.v-vals[u];if(positive(f)!=v)f=h.v+vals[u];assert(positive(f)==v);if(try_both(v,rule(N,u,N+1,f==h.v-vals[u]?1:0,f),true))return 0;}
          else if(w>=0&&(r0&bit(w))){V f=h.v-vals[w];if(positive(f)!=v)f=h.v+vals[w];assert(positive(f)==v);if(try_both(v,rule(N,w,N+1,f==h.v-vals[w]?1:0,f),true))return 0;}
          else if(v==twice(h.v)){if(try_both(v,rule(N,N,N+1,2,v),true))return 0;}
          else if(v==half(h.v)){if(try_both(v,rule(N,N,N+1,3,v),true))return 0;}
       }
    }
    if(got%100==0)cerr<<"cuts "<<got<<" probes "<<tried1<<' '<<tried2<<' '<<combined<<' '<<tries_neither<<'\n';
 }
 final:cout<<"NONE "<<got<<' '<<tried1<<' '<<tried2<<' '<<combined<<' '<<tries_neither<<' '<<routines.size()<<'\n';return 0;
}
