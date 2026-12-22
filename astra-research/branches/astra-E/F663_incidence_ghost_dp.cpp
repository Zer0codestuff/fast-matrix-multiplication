#include <array>
#include <iostream>
#include <fstream>
#include <set>
#include <vector>
#include <cstdint>
#include <iomanip>
#include <cmath>
#include <algorithm>
#include <cassert>
using namespace std;
using Tri=array<int,3>;
struct Ghost {uint8_t code; uint16_t child; Tri tpl;};
struct Row {int g,k,T;vector<Ghost> v;};
static int M[3]={11,11,13},L[3][4][16][16];
static bool alive[4096];
const int SZ=4096;
vector<Tri> ts,phys;
vector<vector<Tri>> figs;
static Tri decode(int s){return {s>>8,s>>4&15,s&15};}
static int key(Tri a){return (a[0]<<8)|(a[1]<<4)|a[2];}
static bool good(Tri P,Tri v){return ((P[0]>>v[0])&(P[1]>>v[1])&(P[2]>>v[2])&1)!=0;}
static bool istrue(Tri t){return ((t[0]&1)==(t[1]>>1))&&((t[1]&1)==(t[2]>>1))&&((t[2]&1)==(t[0]>>1));}
static uint16_t child(Tri P,Tri C,Tri X){
   int v=key({L[0][C[0]][P[0]][X[0]],L[1][C[1]][P[1]][X[1]],L[2][C[2]][P[2]][X[2]]});
   return alive[v]?v:0;
}
static vector<array<uint16_t,8>> base[4096];static Row gh[4096][8];
int main(){
 ifstream in("F592_TEMPLATE_INPUT.txt");
 int nt,no;if(!(in>>nt>>no)||nt!=1197)return 2;
 for(int i=0,x;i<no;i++)in>>x;
 figs.resize(nt);
 for(auto&t:figs){int k;in>>k;t.resize(k);for(auto&r:t)for(int &x:r)in>>x;}
 for(int i=0;i<2;++i)for(int k=0;k<2;++k)for(int j=0;j<2;++j){
   Tri t={2*i+k,2*k+j,2*j+i};ts.push_back(t);if(good({11,11,13},t))phys.push_back(t);
 }
 for(int g=0;g<3;g++)for(int c=0;c<4;c++)for(int P=0;P<16;P++)for(int A0=0;A0<16;A0++){
    int U=0;
    for(int s=0;s<4;s++)if(A0>>s&1)for(int S=0;S<4;S++)if((P>>(s^(c&S))&1)&&(M[g]>>S&1))U|=1<<S;
    L[g][c][P][A0]=U;
 }
 vector<int> states;
 long long allbase=0,allghost=0;
 for(int s=0;s<SZ;++s){
    auto P=decode(s);bool obey=true;for(int g=0;g<3;++g)if(P[g]&~M[g])obey=false;
    if(obey&&any_of(phys.begin(),phys.end(),[&](Tri t){return good(P,t);})){
       alive[s]=true;states.push_back(s);
    }
 }
 for(int s:states){
    auto P=decode(s);set<array<uint16_t,8>> Q;
    for(int k=0;k<8;++k){auto C=ts[k];
       for(const auto&A:figs){array<uint16_t,8> r{};int j=0;for(auto u:A)r[j++]=child(P,C,u);sort(r.begin(),r.end());Q.insert(r);}
       vector<Tri> vis,actual;vector<int> labels;
       for(int a=0;a<4;++a)for(int b=0;b<4;++b)for(int c=0;c<4;++c){Tri t{a,b,c};
         bool ok=any_of(phys.begin(),phys.end(),[&](Tri v){return good(P,{a^(C[0]&v[0]),b^(C[1]&v[1]),c^(C[2]&v[2])});});
         if(ok){vis.push_back(t);if(istrue(t)){labels.push_back(1<<actual.size());actual.push_back(t);}else labels.push_back(0);}
       }
       auto &row=gh[s][k];row.k=k;row.g=actual.size();row.T=(1<<actual.size())-1;set<pair<int,uint16_t>> dupl;
       for(int a=1;a<16;++a)for(int b=1;b<16;++b)for(int c=1;c<16;++c){
          int seen=0;bool ok=true;
          for(size_t j=0;j<vis.size();++j){auto w=vis[j];if((a>>w[0])&(b>>w[1])&(c>>w[2])&1){
              if(!labels[j]){ok=false;break;}seen|=labels[j];}}
          if(ok&&seen){uint16_t ch=child(P,C,{a,b,c});assert(ch);
             if(dupl.insert({seen,ch}).second)row.v.push_back({(uint8_t)seen,ch,{a,b,c}});
          }
       }allghost+=row.v.size();
    }base[s].assign(Q.begin(),Q.end());allbase+=Q.size();
 }
 static double w[SZ],W[SZ],h[256];static int pg[256];
 for(int s:states)w[s]=1.;
 double ratio=0.;
 const int root=key({11,11,13});
 for(int z=0;z<160;++z){
    for(int s:states){
       double v=1e100;
       for(auto&A:base[s]){double g=0;for(auto j:A)g+=w[j];v=min(v,g);}
       for(auto&row:gh[s]){
          fill(h+1,h+row.T+1,1e100);h[0]=0;
          for(int mask=1;mask<=row.T;++mask){
            int p=mask&-mask;
            for(auto& q:row.v)if((q.code&p)&&((mask&q.code)==q.code))h[mask]=min(h[mask],w[q.child]+h[mask^q.code]);
          }v=min(v,h[row.T]);
       }W[s]=v;
    }ratio=W[root];for(int s:states)w[s]=W[s]/ratio;
 }
 double worst=1e100,worstB=1e100;
 for(int s:states){worst=min(worst,W[s]/w[s]);worstB=min(worstB,W[s]);}
 cout<<setprecision(16)<<"states "<<states.size()<<" multiset-full "<<allbase<<" ghost-edge "<<allghost<<" root "<<root<<" rate "<<ratio<<" exponent "<<log2(ratio)<<" sqrt14 "<<sqrt(14.)<<endl;
 // For integer lower certificate, verify against sqrt(14) via floored weights, without crediting a numerical iterate.
 ofstream out("F663_INCIDENCE_LOOKAHEAD_FLOAT_WEIGHT.tsv");
 for(int s:states)out<<s<<" "<<setprecision(17)<<w[s]<<"\n";
}
