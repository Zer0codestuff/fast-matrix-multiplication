#include <array>
#include <iostream>
#include <vector>
#include <map>
#include <algorithm>
#include <cstdint>
#include <string>
using U=__uint128_t;
U rd(std::string s){U x=0;for(char c:s)x=(x<<4)+(c>='a'?c-'a'+10:c-'0');return x;}
std::string hs(U x){if(!x)return "0";std::string s;while(x){s+="0123456789abcdef"[unsigned(x&15)];x>>=4;}std::reverse(s.begin(),s.end());return s;}
struct L{std::array<U,128>p{};int r=0;bool add(U x){for(int i=127;i>=0;i--)if((x>>i)&1){if(!p[i]){p[i]=x;++r;return true;}x^=p[i];}return false;}U rem(U x){for(int i=127;i>=0;i--)if(p[i]&&((x>>i)&1))x^=p[i];return x;}};
struct F{U q;unsigned lo,hi,d;};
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
 int mx1=R0.r+maxd;std::cout<<"one "<<mx1<<" "<<(mx1>=A.r+1)<<"\n";
 if(budget-A.r<2)return 0;
 int want=A.r+2-R0.r;if(maxd*3<want){std::cout<<"two 1 0 0 0\n";return 0;}
 if(want<=3){std::cout<<"two 0 0 0 0\n";return 0;}
 uint64_t inspected=0,passed=0;int maxr=0;
 for(unsigned i=0;i<G.size();i++){
    auto f=G[i];if(f.d<=1)continue;
    for(unsigned j=0;j<G.size();j++){
       if(i==j)continue;auto g=G[j];if(f.d+g.d+maxd<want)continue;
       U x=f.q^g.q;auto it=std::lower_bound(G.begin(),G.end(),x,[](auto a,U b){return a.q<b;});
       unsigned h=(it==G.end()||it->q!=x)?0:it->d;
       // At least one of the three quotient points is heavy. Other possible quotient generators are covered.
       if(f.d+g.d+h<want)continue;++inspected;
       L A0;for(unsigned a=f.lo;a<f.hi;a++)A0.add(P[a].second);for(unsigned a=g.lo;a<g.hi;a++)A0.add(P[a].second);
       if(h)for(unsigned a=it->lo;a<it->hi;a++)A0.add(P[a].second);
       maxr=std::max(maxr,A0.r);
       if(A0.r>=want){if(passed<8)std::cout<<"pass "<<hs(f.q)<<" "<<hs(g.q)<<" "<<A0.r<<"\n";++passed;}
    }
 }
 std::cout<<"two 1 "<<inspected<<" "<<passed<<" "<<maxr<<"\n";
}
