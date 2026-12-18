#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <tuple>
using namespace std;
using u=uint32_t;using u64=uint64_t;
const u P=2147483647u;
u add(u a,u b){u r=a+b;return r<P?r:r-P;}
u neg(u a){return a?P-a:0;}
u mul(u a,u b){return (u64(a)*b)%P;}
u inv(u x){u r=1;for(u e=P-2;e;e>>=1,x=mul(x,x))if(e&1)r=mul(r,x);return r;}
u64 mix(u64 a){a=(a^(a>>30))*0xbf58476d1ce4e5b9ull;a=(a^(a>>27))*0x94d049bb133111ebull;return a^(a>>31);}
using F=array<u,3>;
struct Gate {char op;int a,b;};
struct Tape{int n,g;vector<Gate> gates;vector<int> out;vector<F> values,initial;};
F scale(F a,u b){for(u &x:a)x=mul(x,b);return a;}
F plus3(F a,F b){for(int i=0;i<3;++i)a[i]=add(a[i],b[i]);return a;}
F plus3(F a,F b,u x){return plus3(a,scale(b,x));}
F get(const vector<F>&v,int i){return i>=0?v[i]:scale(v[-i],P-1);}
u pivot(F a){for(u p:a)if(p)return p;return 0;}
u64 code(F a,u r){ // store normalized class along with the first nonzero slot
 if(a[0])return (u64(mul(a[1],r))<<31)|mul(a[2],r);
 if(a[1])return (1ull<<62)|mul(a[2],r);
 if(a[2])return 2ull<<62;
 return 3ull<<62;
}
F decode(u64 h){
 u a=(h>>31)&P,b=h&P; switch(h>>62){case 0:return {1,a,b};case 1:return {0,1,b};default:return {0,0,1};}
}
vector<F> eval(Tape&T){
 auto&v=T.values;int i=T.n+1;
 for(const auto &[op,a,b]:T.gates)v[i++]=op=='A'?plus3(get(v,a),get(v,b)):scale(get(v,a),b);
 vector<F>ret;ret.reserve(T.out.size());for(int j:T.out)ret.push_back(get(v,j));return ret;
}
struct Info{u64 key;u a;};
vector<Info> normalize(const vector<F>&v){
 vector<u>s(v.size()+1,1);vector<Info>ret(v.size());
 for(size_t i=0;i<v.size();++i){u h=pivot(v[i]);ret[i].a=h;s[i+1]=h?mul(s[i],h):s[i];}
 u z=inv(s.back());for(size_t i=v.size();i--;){u a=ret[i].a;ret[i].key=code(v[i],mul(z,s[i]));if(a)z=mul(z,a);}
 return ret;
}
struct Term {array<u64,3> k;u r;};
struct Hash {size_t operator()(const array<u64,2>&v)const{return mix(v[0]^mix(v[1]));}};
array<int,4> count(vector<Term> &A){
 array<int,4> gain{};
 for(int p: {1,2,0}){
   const int q=(p+1)%3,r=(p+2)%3;
   unordered_map<array<u64,2>,int,Hash> groups;groups.reserve(A.size());
   vector<Term> B;vector<F>g;vector<char>merge;
   B.reserve(A.size());g.reserve(A.size());merge.reserve(A.size());
   for(auto const&v:A){
      auto [it,new0]=groups.emplace(array<u64,2>{v.k[q],v.k[r]},int(B.size()));
      if(new0){B.push_back(v);g.push_back({});merge.push_back(false);continue;}
      int j=it->second;
      if(!merge[j]){merge[j]=true;g[j]=scale(decode(B[j].k[p]),B[j].r);}
      g[j]=plus3(g[j],decode(v.k[p]),v.r);
   }
   for(size_t j=0;j<B.size();++j){ if(!merge[j])continue;
      u a=pivot(g[j]);B[j].r=a;if(a)B[j].k[p]=code(g[j],inv(a));}
   B.erase(remove_if(B.begin(),B.end(),[](auto const&v){return !v.r;}),B.end());
   gain[p]=A.size()-B.size();A=move(B);
 }
 return gain;
}
int main(){
 int m,n,k,r;cin>>m>>n>>k>>r;array<Tape,3>T;
 u64 cur=1937213831029ull;
 for(auto &t:T){
   cin>>t.n>>t.g;t.gates.resize(t.g);t.values.resize(t.n+t.g+1);t.out.resize(r);
   for(auto &g:t.gates)cin>>g.op>>g.a>>g.b;
   for(int &j:t.out)cin>>j;
   for(int i=1;i<=t.n;++i)for(u &x:t.values[i])x=(cur=mix(cur))%P;
   t.initial=t.values;
 }
 vector<u> W(r);for(auto &u0:W)cin>>u0;
 auto C1=normalize(eval(T[1]));
 int cuts;cin>>cuts;
 vector<array<int,9>> table;table.reserve(cuts);
 while(cuts--){
   int i,j,a,b,c,d;cin>>i>>j>>a>>b>>c>>d;u x=mul(a>=0?a:P+a,inv(b));u y=mul(c>=0?c:P+c,inv(d));u z=add(1,neg(mul(x,y)));
   auto &t0=T[0];auto &t2=T[2];
   for(int q=0;q<n;++q){
       t0.values[1+i*n+q]=scale(t0.initial[1+j*n+q],x);
       t0.values[1+j*n+q]=t0.initial[1+j*n+q];
   }
   for(int q=0;q<k;++q){
       t2.values[1+q*m+i]=scale(t2.initial[1+q*m+j],y);
       t2.values[1+q*m+j]=scale(t2.initial[1+q*m+j],z);
   }
   auto C0=normalize(eval(t0)),C2=normalize(eval(t2));
   vector<Term>A;A.reserve(r);
   for(int j=0;j<r;++j){u w=mul(W[j],mul(C0[j].a,mul(C1[j].a,C2[j].a)));
       if(w)A.push_back({{C0[j].key,C1[j].key,C2[j].key},w});}
   int death=r-A.size();auto g=count(A);int saved=r-A.size();
   table.push_back({-saved,i,j,a,b,c,d,death,g[0]+g[1]+g[2]});
   for(int q=0;q<n;++q)t0.values[1+i*n+q]=t0.initial[1+i*n+q];
   for(int q=0;q<k;++q){
       t2.values[1+q*m+i]=t2.initial[1+q*m+i];t2.values[1+q*m+j]=t2.initial[1+q*m+j];
   }
 }
 sort(table.begin(),table.end());for(auto const&a:table){for(int j:a)cout<<j<<" ";cout<<"\n";}
}
