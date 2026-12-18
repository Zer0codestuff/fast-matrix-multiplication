#include <array>
#include <algorithm>
#include <vector>
#include <cstdint>
#include <chrono>
#include <iostream>
using U=uint64_t;
struct M{U lo,hi; M operator^(M b)const{return {lo^b.lo,hi^b.hi};}};
struct V{U a=0,b=0;void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);} bool overlap(V q)const{return (a&q.a)||(b&q.b);} V operator|(V q)const{return {a|q.a,b|q.b};}};
struct R{M x;V v;uint8_t w;};
struct E{unsigned q;M x;};
unsigned n,dim,q0,B,W,lim,mx,nowt;int best=10000;
M t0; V pick;
uint64_t work=0;
std::vector<E>A;
std::vector<std::vector<R>>G;
std::vector<std::pair<V,M>> wins;
std::array<std::array<uint64_t,12>,12> stat{};
std::chrono::steady_clock::time_point end;
bool failure=false;
int rank(M m){unsigned Z[32]={};int r=0;U mask=(U(1)<<W)-1;
   for(unsigned i=0;i<B;i++){
       unsigned k=i*W;U v=k>=64?(m.hi>>(k-64)):(m.lo>>k)|((k&&k+W>64)?(m.hi<<(64-k)):0);
       unsigned x=v&mask;
       while(x){int h=31-__builtin_clz(x);if(!Z[h]){Z[h]=x;++r;break;}x^=Z[h];}
   }
   return r;
}
void rec(unsigned st,unsigned rem,unsigned q,M x,V v,int mode){
    if(failure)return;
    if(!rem){
       if((++work&32767)==0&&std::chrono::steady_clock::now()>=end){failure=true;return;}
       if(mode==0){G[q].push_back({x,v,uint8_t(nowt)});return;}
       for(const R&r:G[q^q0]){
          if(r.w+nowt>lim||r.w>nowt||r.v.overlap(v)||(r.w==nowt&&((r.v.a>v.a)||(r.v.a==v.a&&r.v.b>v.b))))continue;
          M t=t0^r.x^x;int k=rank(t),s=k+r.w+nowt;
          ++stat[r.w+nowt][k];if(s<best){best=s;wins.clear();}
          if(s==best&&wins.size()<64){V w=r.v|v;bool b=false;for(auto u:wins)b|=(u.first.a==w.a&&u.first.b==w.b);if(!b)wins.push_back({w,t});}
       }
       return;
    }
    for(unsigned i=st;i+rem<=n;i++){
       V w=v;w.add(i);rec(i+1,rem-1,q^A[i].q,x^A[i].x,w,mode);if(failure)return;
    }
}
int main(){unsigned sec;
 std::cin>>n>>dim>>B>>W>>lim>>sec>>q0>>t0.lo>>t0.hi;
 if(n>128||dim>20||B>11||W>16||B*W>128||lim>10||sec>120)return 2;
 A.resize(n);for(auto&a:A)std::cin>>a.q>>a.x.lo>>a.x.hi;
 G.resize(1<<dim);end=std::chrono::steady_clock::now()+std::chrono::seconds(sec);
 unsigned reached=0;
 for(nowt=0;nowt<=lim/2;nowt++)rec(0,nowt,0,{}, {},0);
 if(!failure)for(nowt=0;nowt<=(lim+1)/2;nowt++){rec(0,nowt,0,{}, {},1);if(failure)break;reached=nowt;}
 std::cout<<(!failure)<<" "<<work<<" "<<best<<" "<<reached<<"\n";
 for(int i=0;i<=int(lim);i++)for(int j=0;j<=int(B);j++)if(stat[i][j])std::cout<<"s "<<i<<" "<<j<<" "<<stat[i][j]<<"\n";
 for(auto&w:wins)std::cout<<"w "<<w.first.a<<" "<<w.first.b<<" "<<w.second.lo<<" "<<w.second.hi<<"\n";
}
