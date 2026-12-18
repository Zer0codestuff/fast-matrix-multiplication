#define main repair_chain3_unused_main
#include "repair_chain3.cpp"
#undef main
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int M,K;cin>>N>>A>>M>>K;assert(N<120&&A==16);
 vector<int> optional(M);for(int&x:optional)cin>>x;
 B target=0;for(int i=0,x;i<K;i++){cin>>x;target|=bit(x);}
 vals.resize(N);
 for(int i=0;i<N;i++){
   for(int j=0;j<16;j++){int c;cin>>c;assert(c%8==0&&abs(c)<=256);I z=I(c)*(I(1)<<(14*(j%8)));if(j<8)vals[i].lo+=z;else vals[i].hi+=z;}
   assert(vals[i]!=V{}&&!bad(vals[i])&&old.emplace(vals[i],i).second);
 }
 for(int i=0;i<N;i++)for(int j=0;j<=i;j++)forms(i,vals[i],j,vals[j],[&](V z,int k){int d=find(z);if(d>=A&&d!=i&&d!=j)orig.push_back(rule(i,j,d,k,z));});
 unordered_map<V,vector<R>,Hash> routines;
 B mask=(bit(N)-1),raw=bit(A)-1;
 long long probes=0,checked=0;
 auto report=[&](B use,B p,const R* a,const vector<R>* r){
    vector<R> tr;assert(closure(use,raw,nullptr,nullptr,&tr)==p);
    if(a){tr.push_back(*a);assert((closure(use,p|bit(N),r,nullptr,&tr)&target)==target);}
    cout<<"SOL "<<checked<<' '<<tr.size()<<' '<<(a!=nullptr)<<'\n';
    for(auto t:tr)cout<<t.a<<' '<<t.b<<' '<<t.z<<' '<<t.k<<' '<<t.s<<'\n';
 };
 for(int a=0;a<M;a++)for(int b=-1;b<a;b++){
    B use=mask^bit(optional[a]);if(b>=0)use^=bit(optional[b]);
    B p=closure(use,raw);checked++;
    if((p&target)==target){report(use,p,nullptr,nullptr);return 0;}
    if(b<0)continue;
    vector<int>L0=present(p),missing=present(use&~p);unordered_set<V,Hash>S;S.reserve(7000);
    for(int g:missing)target_inputs(S,g,L0);
    Builds pool;pool.reserve(7000);assemble(pool,L0);
    for(V h:S){
       auto u=pool.find(h);if(u==pool.end())continue;
       auto s=routines.find(h);if(s==routines.end())s=routines.emplace(h,out_rules(h,N)).first;
       if(!reaches(use,p|bit(N),s->second))continue;
       probes++;if((closure(use,p|bit(N),&s->second)&target)==target){report(use,p,&u->second,&s->second);return 0;}
    }
 }
 cout<<"NONE "<<checked<<' '<<probes<<' '<<routines.size()<<'\n';
}
