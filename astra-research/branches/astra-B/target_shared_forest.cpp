#include <cassert>
#include <iostream>
#include <algorithm>
#include <vector>
#include <bit>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
using namespace std;
using I=long long;using U=uint64_t;
using Row=vector<pair<int,I>>;
int weight=1, bonus=26;
struct H{U a,b;bool operator==(H x)const{return a==x.a&&b==x.b;}bool operator<(H x)const{return a<x.a||(a==x.a&&b<x.b);}};
U split(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct HF{size_t operator()(H h)const{return split(h.a+17)^h.b;}};
H operator-(H h){return {0-h.a,0-h.b};}H operator+(H a,H b){return {a.a+b.a,a.b+b.b};}
H operator-(H a,H b){return a+-b;}
H key(H h){return min(h,-h);}
int unit(I a){return a==0?0:weight+(abs(a)!=1);}
pair<int,int> cost(const Row&A,const Row&B){
 int plus=0,minus=0;int a=0,b=0;
 while(a<A.size()||b<B.size()){
    if(b==B.size()||(a<A.size()&&A[a].first<B[b].first)){plus+=unit(A[a].second);minus+=unit(A[a++].second);}
    else if(a==A.size()||B[b].first<A[a].first){plus+=unit(B[b].second);minus+=unit(B[b++].second);}
    else{I x=A[a++].second,y=B[b++].second;plus+=unit(x+y);minus+=unit(x-y);}
 }
 return {minus,plus};
}
struct Sketch{
 const static int size=1<<20,mask=size-1;
 vector<uint16_t>A,B,C;
 Sketch():A(size),B(size),C(size){}
 void add(H h){
    h=key(h);auto &a=A[split(h.a)&mask],&b=B[split(h.b)&mask],&c=C[split(h.a^h.b)&mask];
    a+=a!=65535;b+=b!=65535;c+=c!=65535;
 }
 int read(H h)const{
    h=key(h);return min({A[split(h.a)&mask],B[split(h.b)&mask],C[split(h.a^h.b)&mask]});
 }
};
struct E{int heur,real,p,s;H k;};
int main(int argc,char**argv){
 if(argc>1)weight=atoi(argv[1]);if(argc>2)bonus=atoi(argv[2]);
 ios::sync_with_stdio(false);cin.tie(nullptr);int N;cin>>N;
 vector<Row>W(N);vector<H>V(N,{0,0});unordered_map<H,int,HF>ref;
 for(int j=0;j<N;j++){
   int n;cin>>n;W[j].resize(n);
   for(auto &[i,c]:W[j]){cin>>i>>c;V[j].a+=U(c)*split(i+0x9e3779b97f4a7c15ULL);V[j].b+=U(c)*split(i+0xbf58476d1ce4e5b9ULL);}
   assert(ref.emplace(V[j],j).second);
 }
 Sketch count;
 for(int i=0;i<N;i++){
   count.add(V[i]);
   for(int j=0;j<i;j++){count.add(V[i]+V[j]);count.add(V[i]-V[j]);}
 }
 unordered_set<H,HF>active;
 auto score=[&](H h,int c){
   if(active.count(h))return weight*16;
   int n=max(1,count.read(h));return max(weight*16,16*c-bonus*int(bit_width(unsigned(n))-1));
 };
 vector<E>B(N);vector<bool>seen(N);vector<int>ready;
 for(int i=0;i<N;i++){
   int c=-weight;for(auto [k,b]:W[i])c+=unit(b);
   H h=key(V[i]);B[i]={score(h,c),c,-1,0,h};
 }
 auto propose=[&](int i,int p,int s,H h,int c){
   int z=score(h,c);const E&e=B[i];
   if(z<e.heur||(z==e.heur&&(active.count(h)>active.count(e.k)||(active.count(h)==active.count(e.k)&&c<e.real))))B[i]={z,c,p,s,h};
 };
 long long total=0;
 for(int n=0;n<N;n++){
   int i=-1;for(int j=0;j<N;j++)if(!seen[j]&&(i<0||B[j].heur<B[i].heur||(B[j].heur==B[i].heur&&B[j].real<B[i].real)))i=j;
   assert(i>=0);seen[i]=true;ready.push_back(i);E e=B[i];total+=e.real;
   cout<<i<<' '<<e.p<<' '<<e.s<<' '<<e.real<<'\n';
   if(active.insert(e.k).second){
      for(int p:ready)for(int s:{1,-1})for(int d:{1,-1}){
         H base=s>0?V[p]:-V[p];H y=base+(d>0?e.k:-e.k);auto it=ref.find(y);
         if(it==ref.end()||seen[it->second])continue;int j=it->second;
         auto [m,x]=cost(W[j],W[p]);propose(j,p,s,e.k,s>0?m:x);
      }
   }
   for(int j=0;j<N;j++)if(!seen[j]){
      auto [a,b]=cost(W[j],W[i]);
      propose(j,i,1,key(V[j]-V[i]),a);propose(j,i,-1,key(V[j]+V[i]),b);
   }
 }
 cout<<"TOTAL "<<total<<'\n';
}
