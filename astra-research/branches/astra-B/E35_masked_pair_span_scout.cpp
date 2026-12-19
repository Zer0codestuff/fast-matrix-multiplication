// Finite-field independent-column certificates for the ordinary FMM pair maps.
// Output triangular null relations which must be reverified over rationals.
#include <array>
#include <cstdint>
#include <vector>
#include <iostream>
#include <map>
#include <fstream>
#include <string>
#include <stdexcept>
using namespace std;
using V=map<int,int>;using R=vector<pair<int,int>>;using W=long long;
int p=65521;
int mod(W y){y%=p;return y<0?y+p:y;}
int inv(int t){int a=t,b=p-2,z=1;for(;b;b>>=1,a=mod(W(a)*a))if(b&1)z=mod(W(z)*a);return z;}
void accumulate(V&v,const R&w,int q){for(auto [k,b]:w){auto it=v.lower_bound(k);if(it==v.end()||it->first!=k)v.emplace_hint(it,k,mod(W(b)*q));else{int r=mod(W(b)*q+it->second);if(r)it->second=r;else v.erase(it);}}}
R norm(const V&v,int q){R w;w.reserve(v.size());for(auto [i,b]:v)w.emplace_back(i,mod(W(q)*b));return w;}
int parse(const string&t){int j=0;for(int u=(t[0]=='-');u<t.size();u++)j=mod(W(j)*10+t[u]-'0');return t[0]=='-'?mod(-j):j;}
int main(int argc,char**argv){
 if(argc!=4)return 1;int phase=stoi(argv[1]);p=stoi(argv[2]);ofstream o(argv[3]); string header; int a,b,c,n,ignored;
 if(!(cin>>header>>a>>b>>c>>n)||header!="FMMQ1")throw runtime_error("invalid FMMQ1");
 int D[3]={a*b,b*c,c*a};int A=(phase+1)%3,B=(phase+2)%3; vector<R>P(D[A]*D[B]),Q(D[A]*D[B]);
 o<<"{\"prime\":"<<p<<",\"phase\":"<<phase<<",\"relations\":[";
 int zeros=0;size_t largest=0;
 for(int l=0;l<n;l++){
   cin>>header>>header;array<R,3>T;
   for(int k=0;k<3;k++){int s;cin>>s;while(s--){cin>>ignored>>header;int x=parse(header);if(x)T[k].emplace_back(ignored,x);}}
   V v,w;w[l]=1;
   for(auto [i,x]:T[A])for(auto[j,y]:T[B])v[i*D[B]+j]=mod(W(x)*y);
   while(!v.empty()){
    auto [i,x]=*v.begin();
    if(P[i].empty()){
      int t=inv(x);P[i]=norm(v,t);Q[i]=norm(w,t);largest=max(largest,v.size());break;
    }
    accumulate(v,P[i],p-x);accumulate(w,Q[i],p-x);
   }
   if(v.empty()){
      if(zeros++)o<<',';o<<"{\"pivot\":"<<l<<",\"support\":[";
      bool first=true;for(auto [j,x]:w){if(!first)o<<',';first=false;o<<'['<<j<<','<<(x>p/2?x-p:x)<<']';}o<<"]}";o.flush();
   }
 }
 o<<"],\"products\":"<<n<<",\"modular_pair_rank\":"<<n-zeros<<",\"largest_pivot\":"<<largest<<"}\n";
 cerr<<"done "<<phase<<" rank "<<n-zeros<<" relations "<<zeros<<" largest "<<largest<<endl;
}
