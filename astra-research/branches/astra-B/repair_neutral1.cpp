#define main repair_chain3_unused_main
#include "repair_chain3.cpp"
#undef main
#include <random>
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int M,K;cin>>N>>A>>M>>K;assert(N<120&&A==16);
 int limit=argc>1?atoi(argv[1]):200,seed=argc>2?atoi(argv[2]):64;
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
 long long probes=0,sols=0;
 struct S{int u;V h;R b;};
 vector<S> pile;
 for(int u:optional){
   B use=mask^bit(u),p=closure(use,raw);
   if((p&target)==target){
     vector<R> tr;assert(closure(use,raw,nullptr,nullptr,&tr)==p);
     cout<<"SOL "<<u<<' '<<tr.size()<<" 0\n";for(auto t:tr)cout<<t.a<<' '<<t.b<<' '<<t.z<<' '<<t.k<<' '<<t.s<<'\n';
     return 0;
   }
   auto L0=present(p);Builds first;first.reserve(6000);assemble(first,L0);
   for(auto &[h,a]:first){
      auto s=routines.find(h);if(s==routines.end())s=routines.emplace(h,out_rules(h,N)).first;
      if(!reaches(use,p|bit(N),s->second))continue;
      probes++;auto q=closure(use,p|bit(N),&s->second);
      if((q&target)==target){pile.push_back({u,h,a});sols++;}
   }
 }
 // Shuffle neutral destinations so the requested frontier is not biased by the first deleted helper.
 mt19937 rng(seed);shuffle(pile.begin(),pile.end(),rng);
 for(int j=0;j<min(limit,int(pile.size()));j++){
   auto[u,h,a]=pile[j];B use=mask^bit(u),p;vector<R> tr;p=closure(use,raw,nullptr,nullptr,&tr);tr.push_back(a);
   assert((closure(use,p|bit(N),&routines.at(h),nullptr,&tr)&target)==target);
   cout<<"NEUTRAL "<<u<<' '<<tr.size()<<" 1\n";
   for(auto t:tr)cout<<t.a<<' '<<t.b<<' '<<t.z<<' '<<t.k<<' '<<t.s<<'\n';
 }
 cout<<"TOTAL "<<sols<<' '<<probes<<' '<<routines.size()<<'\n';
}
