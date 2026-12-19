#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <cassert>
#include <set>
#include <random>
using U=uint64_t;
U mx(int u,int w){U r=0;for(int i=0;i<6;i++)if(w>>i&1)r|=U(u)<<(6*i);return r;}
struct R{
 std::array<U,36> g{};int n=0;
 U rem(U x)const{for(int j=35;j>=0;j--)if(x>>j&1)x^=g[j];return x;}
 bool add(U x){for(;x;){int j=63-__builtin_clzll(x);if(g[j])x^=g[j];else{g[j]=x;n++;return true;}}return false;}
};
struct Cells{U q,g;std::vector<U> a;R red;};
int main(){
 int k,m;std::cin>>k>>m;std::vector<U>A;for(int u=1;u<64;u++)for(int w=1;w<64;w++)A.push_back(mx(u,w));R NS;for(int i=0;i<15;i++){U x;std::cin>>x;NS.add(x);}assert(NS.n==15);std::vector<U>tg;for(int i=0;i<9;i++){U x;std::cin>>x;tg.push_back(x);}
 uint64_t all=0;unsigned found=0;std::set<std::vector<U>> Seen;std::mt19937_64 rr(544);unsigned cap=250;
 for(int h=0;h<m;h++){
  int dim,n0;std::cin>>dim>>n0;std::vector<U>nat;R H,N0;for(int i=0;i<15-dim;i++){U x;std::cin>>x;H.add(x);}for(int i=0;i<n0;i++){U x;std::cin>>x;nat.push_back(x);N0.add(x);assert(!H.rem(x));}assert(H.n==15-dim&&N0.n==n0);for(auto t:tg)assert(!H.rem(t));
  std::vector<Cells>V;std::unordered_map<U,int>B;for(auto x:A){U g=NS.rem(x);if(!g)continue;U q=H.rem(x);assert(q);auto j=B.find(q);if(j==B.end()){B[q]=V.size();V.push_back(Cells{q,g,{},{}});j=B.find(q);}auto&c=V[j->second];assert(g==c.g);c.a.push_back(x);c.red.add(N0.rem(x));}
  uint64_t tot=0;bool ok=false;int need=15-n0;
  auto go=[&](Cells const*a,Cells const*b,Cells const*c){
   if(ok)return;int n=a->a.size()+(b?b->a.size():0)+(c?c->a.size():0);if(n<need)return;tot++;R P;
   if(a)for(auto x:a->red.g)P.add(x);if(b)for(auto x:b->red.g)P.add(x);if(c)for(auto x:c->red.g)P.add(x);if(P.n<need)return;R W=N0;auto X=nat;
   for(auto* u:{a,b,c})if(u)for(auto x:u->a)if(W.n<15&&W.add(x))X.push_back(x);assert(W.n==15);for(auto z:tg)assert(!W.rem(z));
   ok=true;std::cout<<"WIN "<<h<<" "<<dim<<" "<<X.size()-nat.size()<<"\n";for(auto x:X)std::cout<<x<<" ";std::cout<<"\n";
  };
  if(dim==1){for(auto&a:V)go(&a,nullptr,nullptr);}
  else if(dim==2){
   assert(need>=4);
   for(auto const&a:V){if(ok)break;if(a.a.size()<2)continue;for(auto const&b:V){if(a.g==b.g)continue;auto j=B.find(a.q^b.q);Cells const*c=j==B.end()?nullptr:&V[j->second];if((b.a.size()>=2&&b.q<a.q)||(c&&c->a.size()>=2&&c->q<a.q)||(c&&c->q<b.q))continue;go(&a,&b,c);}}
  } else if(dim==3){
   assert(need==8);struct Plane{U a,b;int p;R red;};std::vector<Plane>L;std::array<uint64_t,8> hist{};
   auto get=[&](U q)->Cells const*{auto i=B.find(q);return i==B.end()?nullptr:&V[i->second];};
   for(auto const&a:V){if(a.a.size()<2)continue;for(auto const&b:V){if(a.g==b.g)continue;auto*c=get(a.q^b.q);if((b.a.size()>=2&&b.q<a.q)||(c&&c->a.size()>=2&&c->q<a.q)||(c&&c->q<b.q))continue;if(a.a.size()+b.a.size()+(c?c->a.size():0)<4)continue;R P;for(auto x:a.red.g)P.add(x);for(auto x:b.red.g)P.add(x);if(c)for(auto x:c->red.g)P.add(x);if(P.n<4)continue;assert(P.n<=7);hist[P.n]++;L.push_back({a.q,b.q,P.n,P});}}
   std::cout<<"PLANES "<<h<<" "<<L.size();for(int i=4;i<=7;i++)std::cout<<" "<<hist[i];std::cout<<"\n";std::cout.flush();
   std::sort(L.begin(),L.end(),[](auto&a,auto&b){return a.p>b.p;});
   for(auto const&P:L){if(Seen.size()>=cap)break;U a=P.a,b=P.b,c=a^b;U ga=get(a)->g,gb=get(b)->g,gc=ga^gb;
    for(auto const&e:V){if(e.g==ga||e.g==gb||e.g==gc)continue;bool good=true;std::array<Cells const*,4>Q{&e,get(e.q^a),get(e.q^b),get(e.q^c)};int count=0;
     for(auto*q:Q)if(q){if(q->q<e.q){good=false;break;}count+=q->a.size();}if(!good||count+P.p<8)continue;R K=P.red;for(auto*q:Q)if(q)for(auto x:q->red.g)K.add(x);tot++;if(K.n<8)continue;
     std::array<Cells const*,7> Z{get(a),get(b),get(c),Q[0],Q[1],Q[2],Q[3]};std::vector<U>Cand;for(auto* u:Z)if(u)for(auto x:u->a)Cand.push_back(x);
     for(unsigned ntry=0;ntry<4&&Seen.size()<cap;ntry++){
      if(ntry)std::shuffle(Cand.begin(),Cand.end(),rr);R W=N0;auto X=nat;
      for(auto x:Cand)if(W.n<15&&W.add(x))X.push_back(x);assert(W.n==15);for(auto z:tg)assert(!W.rem(z));
      std::sort(X.begin(),X.end());if(!Seen.insert(X).second)continue;
      ok=true;std::cout<<"WIN "<<h<<" "<<dim<<" "<<X.size()-nat.size()<<"\n";for(auto x:X)std::cout<<x<<" ";std::cout<<"\n";
     }
     if(Seen.size()>=cap)break;
    }
   }
  }else assert(false);
  std::cout<<"CHECK "<<h<<" "<<dim<<" "<<n0<<" "<<V.size()<<" "<<tot<<" "<<ok<<"\n";std::cout.flush();all+=tot;found+=ok;if(Seen.size()>=cap)break;
 }
 std::cout<<"DONE "<<m<<" "<<all<<" "<<found<<"\n";
}
