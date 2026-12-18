#include <array>
#include <iostream>
#include <vector>
#include <map>
#include <algorithm>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <chrono>
using U=__uint128_t;
U rd(std::string s){U x=0;for(char c:s)x=(x<<4)+(c>='a'?c-'a'+10:c-'0');return x;}
std::string hs(U x){if(!x)return "0";std::string s;while(x){s+="0123456789abcdef"[unsigned(x&15)];x>>=4;}std::reverse(s.begin(),s.end());return s;}
struct L{std::array<U,128>p{};int r=0;bool add(U x){for(int i=127;i>=0;i--)if((x>>i)&1){if(!p[i]){p[i]=x;++r;return true;}x^=p[i];}return false;}U rem(U x){for(int i=127;i>=0;i--)if(p[i]&&((x>>i)&1))x^=p[i];return x;}};
struct F{U q;unsigned lo,hi,d;};
struct H128{size_t operator()(U x)const{uint64_t t=uint64_t(x)^(uint64_t(x>>64)*0xa0761d6478bd642fULL);t^=t>>30;t*=0xbf58476d1ce4e5b9ULL;t^=t>>27;t*=0x94d049bb133111ebULL;return t^(t>>31);}};
int main(){
 int a,b,n,budget;std::cin>>a>>b>>n>>budget;if(a*b>128||a>12||b>12)return 2;
 L A;for(int j=0;j<n;j++){std::string s;std::cin>>s;A.add(rd(s));}
 std::vector<std::pair<U,U>>P;P.reserve(size_t((1<<a)-1)*((1<<b)-1));L R0;
 for(int x=1;x<(1<<a);x++)for(int y=1;y<(1<<b);y++){
    U w=0;for(int i=0;i<a;i++)if((x>>i)&1)w|=U(y)<<(b*i);U q=A.rem(w);if(!q)R0.add(w);P.push_back({q,w});
 }
 std::sort(P.begin(),P.end());std::vector<F>G;std::map<int,int>H;int maxd=0,n0=0;
 for(unsigned i=0,j;i<P.size();i=j){
    for(j=i+1;j<P.size()&&P[j].first==P[i].first;j++){}
    if(!P[i].first){n0=j-i;continue;}
    L L0;for(unsigned k=i;k<j;k++){P[k].second=R0.rem(P[k].second);L0.add(P[k].second);}int d=L0.r;
    G.push_back({P[i].first,i,j,unsigned(d)});++H[d];maxd=std::max(maxd,d);
 }
 std::cout<<"s "<<A.r<<" "<<R0.r<<" "<<n0<<" "<<G.size()<<" "<<P.size()<<" "<<maxd<<"\n";
 for(auto [d,k]:H)std::cout<<"h "<<d<<" "<<k<<"\n";
 if(budget-A.r!=3||budget-R0.r<=7)return 3;
 std::unordered_map<U,unsigned,H128>I;I.reserve(G.size()*2);
 for(unsigned i=0;i<G.size();i++)I[G[i].q]=i;
 auto lookup=[&](U x)->const F*{auto i=I.find(x);return i==I.end()?nullptr:&G[i->second];};
 auto add=[&](L&A,const F*f){if(f)for(unsigned j=f->lo;j<f->hi;j++)A.add(P[j].second);};
 int trials=0,passed=0;uint64_t cases=0;auto end=std::chrono::steady_clock::now()+std::chrono::seconds(70);
 for(auto&f:G){
    if(f.d<2)continue;
    if(std::chrono::steady_clock::now()>=end){std::cout<<"end 0 "<<trials<<" "<<cases<<" "<<passed<<"\n";return 0;}
    ++trials;L F0;add(F0,&f);if(F0.r!=int(f.d))return 4;
    unsigned need=budget-R0.r-F0.r;
    std::unordered_map<U,unsigned,H128>HH;std::vector<std::pair<U,unsigned>>heavy;unsigned maximum=1;
    auto norm=[&](U x){return std::min(x,x^f.q);};
    auto extend=[&](L&A,U x){add(A,lookup(x));add(A,lookup(x^f.q));};
    for(auto&g:G){
       if(g.q==f.q)continue;U x=g.q^f.q;const F*h=lookup(x);
       if(h&&x<g.q)continue;
       if(!h&&g.d<2)continue;
       L A0=F0;add(A0,&g);add(A0,h);unsigned d=A0.r-F0.r;
       if(d>=2){U z=norm(g.q);heavy.push_back({z,d});HH.emplace(z,d);maximum=std::max(maximum,d);}
    }
    auto weight=[&](U x){auto i=HH.find(x);return i!=HH.end()?i->second:((lookup(x)||lookup(x^f.q))?1u:0u);};
    uint64_t count=0;unsigned seen=0;int wins0=passed;
    auto verify=[&](std::pair<U,unsigned>z,U w,unsigned w1){
       if(z.first==w||!w)return;
       U x=w^z.first;unsigned r=weight(x);
       if(z.second+w1+r<need)return;
       ++count;L A0=F0;extend(A0,z.first);extend(A0,w);extend(A0,x);
       unsigned t=A0.r-F0.r;seen=std::max(seen,t);
       if(t>=need){if(passed<8)std::cout<<"pass "<<hs(f.q)<<" "<<hs(z.first)<<" "<<hs(w)<<" "<<A0.r+R0.r<<"\n";++passed;}
    };
    if(maximum*3>=need)for(auto z:heavy){
        if(z.second+2*maximum<need)continue;
        if(z.second+2>=need){
           for(auto&g:G){if(g.q==f.q)continue;U w=norm(g.q);if(w!=g.q&&lookup(w))continue;verify(z,w,weight(w));}
        }else{
           for(auto w:heavy)if(z.second+w.second+maximum>=need)verify(z,w.first,w.second);
        }
    }
    cases+=count;
    std::cout<<"test "<<hs(f.q)<<" "<<need<<" "<<heavy.size()<<" "<<maximum<<" "<<count<<" "<<seen<<" "<<passed-wins0<<"\n";
 }
 std::cout<<"end 1 "<<trials<<" "<<cases<<" "<<passed<<"\n";
}
