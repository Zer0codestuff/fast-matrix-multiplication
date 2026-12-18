#define main repair_chain3_unused_main
#include "repair_chain3.cpp"
#undef main
#include <random>
#include <functional>
struct S4{V h;R b;vector<R> turns;B got;int score;};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int M,K;cin>>N>>A>>M>>K;assert(N<120&&A==16);
 int start=argc>1?atoi(argv[1]):0,limit=argc>2?atoi(argv[2]):999999,beam=argc>3?atoi(argv[3]):4,seed=argc>4?atoi(argv[4]):29;
 vector<int> optional(M);for(int&x:optional)cin>>x;
 B target=0;for(int i=0,x;i<K;i++){cin>>x;target|=bit(x);}
 vals.resize(N);
 for(int i=0;i<N;i++){
   for(int j=0;j<16;j++){int c;cin>>c;assert(c%8==0&&abs(c)<=256);I z=I(c)*(I(1)<<(14*(j%8)));if(j<8)vals[i].lo+=z;else vals[i].hi+=z;}
   assert(vals[i]!=V{}&&!bad(vals[i])&&old.emplace(vals[i],i).second);
 }
 for(int i=0;i<N;i++)for(int j=0;j<=i;j++)forms(i,vals[i],j,vals[j],[&](V z,int k){int d=find(z);if(d>=A&&d!=i&&d!=j)orig.push_back(rule(i,j,d,k,z));});
 vector<S4> stack;B mask=(bit(N)-1),raw=bit(A)-1;mt19937 rr(seed);
 auto popcount=[](B z){return __builtin_popcountll(U(z))+__builtin_popcountll(U(z>>64));};
 auto get=[&](int i){return i<N?vals[i]:stack[i-N].h;};
 long long checked=0,probes=0,nodes=0,where=-1;
 auto close=[&](B use,B reached,const vector<R>* extra,vector<R>* trace=nullptr,int depth=-1){
    if(depth<0)depth=stack.size();
    for(;;){
       B init=reached;
       auto pass=[&](const vector<R>&rs){for(const auto&t:rs)if((use&bit(t.z))&&!(reached&bit(t.z))&&(t.need&reached)==t.need){reached|=bit(t.z);if(trace)trace->push_back(t);}};
       pass(orig);for(int j=0;j<depth;j++)pass(stack[j].turns);if(extra)pass(*extra);
       if(reached==init)return reached;
    }
 };
 auto describe=[&](B allowed){
    vector<R> t;B r0=close(allowed,raw,nullptr,&t,0);
    for(int i=0;i<stack.size();i++){
       t.push_back(stack[i].b);
       r0=close(allowed,r0|bit(N+i),nullptr,&t,i+1);
    }
    assert((r0&target)==target);
    cout<<"SOL "<<where<<' '<<t.size()<<' '<<stack.size()<<'\n';
    for(auto T:t)cout<<T.a<<' '<<T.b<<' '<<T.z<<' '<<T.k<<' '<<T.s<<'\n';
 };
 function<bool(B,B,int)> dfs=[&](B use,B seen,int remaining){
    if((seen&target)==target){describe(use);return true;}
    if(!remaining)return false;
    nodes++;int ni=stack.size()+N;vector<int> available=present(seen);for(int i=N;i<ni;i++)available.push_back(i);
    auto missing=present(use&~seen);
    unordered_set<V,Hash>S;S.reserve(7000);
    auto note=[&](V y){V h=positive(y);if(h==V{}||old.count(h))return;for(auto&r:stack)if(r.h==h)return;S.insert(h);};
    for(int i:missing){
       V v=vals[i];note(twice(v));note(half(v));
       for(int a:available){V x=get(a);note(v+x);note(v-x);}
    }
    Builds pool;pool.reserve(7000);
    for(int i=0;i<available.size();i++){
       int a=available[i];V x=get(a);
       for(int j=0;j<=i;j++){
          int b=available[j];V y=get(b);
          forms(a,x,b,y,[&](V v,int k){V h=positive(v);if(S.count(h))pool.emplace(h,rule(a,b,ni,k,v));});
       }
    }
    vector<S4> front;
    for(auto &[h,b]:pool){
       auto v=out_rules(h,ni);
       for(int i=N;i<ni;i++)forms(ni,h,i,get(i),[&](V z,int k){int q=find(z);if(q>=A)v.push_back(rule(ni,i,q,k,z));});
       if(!reaches(use,seen|bit(ni),v))continue;
       probes++;B ready=close(use,seen|bit(ni),&v);
       if((ready&target)==target){stack.push_back({h,b,move(v),ready,0});describe(use);return true;}
       if(remaining>1){
          // Prefer quickly making many mandatory values, then enabling an old helper.
          int k=popcount((ready&~seen)&target)*9 + popcount(ready&~seen)*2;
          front.push_back({h,b,move(v),ready,k});
       }
    }
    if(remaining>1){
       shuffle(front.begin(),front.end(),rr);stable_sort(front.begin(),front.end(),[](auto &a,auto&b){return a.score>b.score;});
       for(int i=0;i<min(beam,int(front.size()));i++){
          stack.push_back(move(front[i]));if(dfs(use,stack.back().got,remaining-1))return true;stack.pop_back();
       }
    }
    return false;
 };
 for(int a=0;a<M;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)for(int d=0;d<c;d++){
    where++;if(where<start)continue;if(checked==limit)goto final;
    B use=mask^bit(optional[a])^bit(optional[b])^bit(optional[c])^bit(optional[d]);B r0=close(use,raw,nullptr);
    checked++;if(dfs(use,r0,3))return 0;
    if(checked%200==0)cerr<<"cuts "<<checked<<" nodes "<<nodes<<" probes "<<probes<<'\n';
 }
 final:cout<<"NONE "<<checked<<' '<<nodes<<' '<<probes<<'\n';
}
