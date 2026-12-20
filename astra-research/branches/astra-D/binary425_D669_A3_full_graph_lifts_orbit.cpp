#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <fstream>
#include <sstream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;using U=uint32_t;using W=uint64_t;
struct E{array<U,20>P{},Q{};int r=0;void ins(U a,U b=0){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j],b^=Q[j];else{P[j]=a;Q[j]=b;++r;return;}}}pair<U,U>solve(U a)const{U r=0;while(a){int j=31-__builtin_clz(a);if(!P[j])return {a,r};a^=P[j],r^=Q[j];}return {0,r};}pair<U,U>div(U a)const{U r=0;for(int j=19;j>=0;j--)if(a>>j&1 && P[j])a^=P[j],r^=Q[j];return {a,r};}};
U dy(U a,U b){U z=0;for(U i=0;i<3;i++)if(a>>i&1)z|=b<<(5*i);return z;}
vector<array<U,3>>B;map<uint64_t,array<bool,155>>Plan;
vector<array<U,3>>ALines;
void init(){
 set<U>M;
 for(U a=1;a<32;a++)for(U b=a+1;b<32;b++)for(U c=b+1;c<32;c++)if(c!=(a^b)){
  array<U,3>V{a,b,c};U m=0;for(U i=1;i<8;i++){U x=0;for(U j=0;j<3;j++)if(i>>j&1)x^=V[j];m|=1u<<x;}M.insert(m);
 }
 for(U m:M){
  E P;array<U,3>v{};U d=0;
  for(U j=1;j<32;j++)if((m>>j&1)&&P.solve(j).first){P.ins(j);v[d++]=j;}
  assert(d==3);B.push_back(v);
 }
 for(U a=1;a<16;a++)for(U b=a+1;b<16;b++)if(b<(a^b))ALines.push_back({a,b,a^b});
 assert(B.size()==155&&ALines.size()==35);
}
struct St{uint64_t charts=0,Ws=0,nodes=0,can=0,F=0,graph=0,fibre=0,lines8=0,lines10=0,rank7=0;};
struct Atom{U a,b,c;};
struct Search{
 uint64_t id;St&S;
 array<array<pair<U,U>,32>,8>V{};
 vector<Atom>C;
 array<U,32>Wb{};array<E,64>suffix{};
 array<array<U,2>,3>basisA{};
 vector<U>chosen;
 unordered_set<W>seen;
 Search(uint64_t j,string L,St&S):id(j),S(S){
  E P;const char*s=L.c_str()+5;
  auto read=[&](){U x=0;while(*s==' ')++s;while(*s>='0'&&*s<='9')x=x*10+(*s++-'0');assert(x);return x;};
  for(int j=0;j<11;j++){U a=read(),b=read();P.ins(dy(a,b),1u<<j);}assert(P.r==11);
  for(U a=0;a<8;a++)for(U b=0;b<32;b++){
   V[a][b]=P.div(dy(a,b));if(a&&b&&!V[a][b].first)C.push_back({a,b,V[a][b].second});
  }
  for(int j=int(C.size())-1;j>=0;j--){suffix[j]=suffix[j+1];suffix[j].ins(C[j].c);}
 }
 void finish(const E&G,array<U,3>w){
  ++S.F;array<U,32>F0{};array<U,64>F1{};W key=0;array<U,11>V0{};
  for(U j=0;j<11;j++){auto[z,b]=G.solve(1u<<j);assert(!z);key|=W(b)<<(5*j);V0[j]=b;}
  if(!seen.insert(key).second)return;++S.graph;
  for(U x=1;x<32;x++)F0[x]=F0[x&(x-1)]^V0[__builtin_ctz(x)];
  for(U x=1;x<64;x++)F1[x]=F1[x&(x-1)]^V0[5+__builtin_ctz(x)];
  auto F=[&](U x){return F0[x&31]^F1[x>>5];};
  array<U,16>T{};for(U i=1;i<8;i++){U b=0;for(U j=0;j<3;j++)if(i>>j&1)b^=w[j];T[1]|=1u<<b;}
  for(auto[a,b,c]:C){
   if(F(c)==0)T[a<<1]|=1u<<b;
   if(F(c)==Wb[b])T[a<<1|1]|=1u<<b;
  }
  array<U,32>M{};U n=0;
  for(U a=1;a<16;a++){
   U cnt=__builtin_popcount(T[a]);if(cnt>7)return;n+=cnt;
   for(U q=T[a];q;q&=q-1)if(++M[__builtin_ctz(q)]>15)return;
  }
  assert(n>=14);if(n<16)return;++S.fibre;
  U lines=0;E P;
  for(auto[a,b,c]:ALines)for(U x=T[a];x;x&=x-1)for(U y=T[b];y;y&=y-1){
   U u=__builtin_ctz(x),v=__builtin_ctz(y);
   if(u==v||!(T[c]>>(u^v)&1))continue;++lines;
   auto [r,k]=V[a>>1][v];P.ins((r<<5)|(F(k)^(a&1?Wb[v]:0)));
  }
  if(lines<8)return;++S.lines8;if(lines>=10)++S.lines10;
  if(P.r!=6)return;++S.rank7;
  cout<<"CLEAN14 "<<id<<" W "<<w[0]<<' '<<w[1]<<' '<<w[2]<<" lines "<<lines<<" ATOMS";
  for(U a=1;a<16;a++)for(U b=T[a];b;b&=b-1)cout<<' '<<a<<','<<__builtin_ctz(b);
  cout<<'\n';
 }
 void dfs(U i,const E&G,const E&A,array<U,3>w){
  ++S.nodes;if(G.r==11){finish(G,w);return;}
  if(G.r>=5){
   E R=G;for(U x:suffix[i].P)R.ins(x);if(R.r<11)return;
  }
  if(G.r>=6){
   array<U,16>ac{};array<U,32>bc{};ac[1]=7;
   for(U i=1;i<8;i++){U b=0;for(U j=0;j<3;j++)if(i>>j&1)b^=w[j];bc[b]=1;}
   for(auto[a,b,c]:C){
    const auto [v,k]=G.solve(c);if(v)continue;
    if(k==0&&(++ac[a<<1]>7||++bc[b]>15))return;
    if(k==Wb[b]&&(++ac[a<<1|1]>7||++bc[b]>15))return;
   }
  }
  for(U j=i;j+11-G.r<=C.size();j++){
   const auto[a,b,c]=C[j];const auto [v,k]=G.solve(c);if(!v)continue;
   E H=A;H.ins(a);
   // Normalize exactly by the three-dimensional shear A' -> distinguished A ray;
   // whether a projected literal atom admits any lift is invariant under that shear.
   for(auto z:{0u,Wb[b]}){
    E R=G;R.ins(v,k^z);
    bool ok=true;
    for(U p=0;p<j;p++){
     auto [t,y]=R.solve(C[p].c);if(t||G.solve(C[p].c).first==0)continue;
     if(y==0||y==Wb[C[p].b]){ok=false;break;}
    }
    if(ok){++S.can;dfs(j+1,R,H,w);}
    if(H.r>A.r||!Wb[b])break;
   }
  }
 }
 void run(){
  ++S.charts;
  for(U jj=0;jj<B.size();jj++){
   if(!Plan.empty()&&!Plan.at(id)[jj])continue;
   const auto w=B[jj];++S.Ws;E P;P.ins(w[0]);P.ins(w[1]);P.ins(w[2]);for(U b=1;b<32;b++)Wb[b]=P.div(b).first;
   seen.clear();dfs(0,E{},E{},w);
   if(S.Ws%20==0)cerr<<"partial "<<id<<" W "<<S.Ws<<" nodes "<<S.nodes<<" full "<<S.F<<" distinct "<<S.graph<<" fibres "<<S.fibre<<" rank6 "<<S.rank7<<endl;
  }
  cerr<<"progress "<<id<<" chart "<<S.charts<<" W "<<S.Ws<<" nodes "<<S.nodes<<" canonical "<<S.can<<" full "<<S.F<<" distinct "<<S.graph<<" fibres "<<S.fibre<<" lines8 "<<S.lines8<<" lines10 "<<S.lines10<<" rank6 "<<S.rank7<<endl;
 }
};
int main(int argc,char**argv){
 init();string l;St S;int lo=stoi(argv[1]),hi=stoi(argv[2]);unsigned n=0;
 if(argc>3){
  ifstream f(argv[3]);assert(f);while(getline(f,l)){
   istringstream I(l);uint64_t id;U j;I>>id;assert(I&&!Plan.contains(id));
   auto&P=Plan[id];while(I>>j){assert(j<155);P[j]=true;}
  }
  assert(Plan.size()==377);
 }
 while(getline(cin,l))if(l.starts_with("REP ")){
  if(++n<unsigned(lo)||n>unsigned(hi))continue;auto j=l.find(" PASS ");
  Search(stoull(l.substr(4,j-4)),l.substr(j+1),S).run();
 }
 cout<<"SUMMARY reps "<<S.charts<<" W "<<S.Ws<<" nodes "<<S.nodes<<" canonical "<<S.can<<" full "<<S.F<<" distinct "<<S.graph<<" fibres "<<S.fibre<<" lines8 "<<S.lines8<<" lines10 "<<S.lines10<<" rank6 "<<S.rank7<<endl;
}
