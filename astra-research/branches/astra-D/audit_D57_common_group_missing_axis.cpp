#include <cassert>
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <climits>
using namespace std;
int p,N,H;vector<long long> price;struct Pattern{int id;vector<pair<pair<int,int>,int>> h;};
vector<Pattern> P;array<int,12> x{},w{};vector<long long> best;vector<array<int,12>> part;
long long tested=0;void rec(int i,int rem,int u){
 if(i==p){assert(rem==0);tested++;for(int q=0;q<H;q++){
   long long n=0;for(auto [ab,m]:P[q].h){n+=m*price[x[ab.first]+x[ab.second]];if(n>=best[q])break;}
   if(n<best[q]){best[q]=n;part[q]=x;}
  }return;
 }
 int k=p-i;for(int a=min(u,rem-k+1);a>0&&k*a>=rem;a--){x[i]=a;rec(i+1,rem-a,a);}
}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);while(cin>>p>>N>>H){assert(p<=12);price.assign(2*N+1,0);for(auto& x:price)cin>>x;
  P.clear();for(int k=0;k<H;k++){int i,d;cin>>i>>d;Pattern z{i,{}};for(int h=0;h<d;h++){int a,b,m;cin>>a>>b>>m;assert(0<=a&&a<=b&&b<p&&m>0);z.h.push_back({{a,b},m});}P.push_back(z);}
  best.assign(H,LLONG_MAX);part.assign(H,{});tested=0;rec(0,N,N);int t=min_element(best.begin(),best.end())-best.begin();cout<<N<<' '<<P[t].id<<' '<<best[t]<<' '<<tested;for(int i=0;i<p;i++)cout<<' '<<part[t][i];cout<<'\n'<<flush;
 }}
