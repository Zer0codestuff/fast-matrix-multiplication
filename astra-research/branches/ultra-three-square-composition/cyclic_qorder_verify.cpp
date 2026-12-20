#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <utility>
using namespace std;
using K=int64_t;
struct Q{K a=0,b=0;};
K k;
K ad(K a,K b){K c;if(__builtin_add_overflow(a,b,&c))abort();return c;}
K su(K a,K b){K c;if(__builtin_sub_overflow(a,b,&c))abort();return c;}
K mu(K a,K b){K c;if(__builtin_mul_overflow(a,b,&c))abort();return c;}
Q mul(Q x,Q y){K bd=mu(x.b,y.b);return{su(mu(x.a,y.a),bd),ad(ad(mu(x.a,y.b),mu(x.b,y.a)),mu(k,bd))};}
void plusq(Q&x,Q y){x={ad(x.a,y.a),ad(x.b,y.b)};}
bool zero(Q x){return !x.a&&!x.b;}
bool one(Q x){return x.a==1&&!x.b;}
struct Term{Q w;array<vector<pair<unsigned,Q>>,3> v;};
int main(int argc,char**argv){
 for(int q=1;q<argc;q++){
  ifstream f(argv[q]);int n,r;f>>n>>r>>k;assert(f&&n>0&&n<100&&r>0);
  unsigned m=n*n;vector<Term>T(r);vector<vector<pair<int,Q>>> pools(m);
  for(int h=0;h<r;h++){
   auto&t=T[h];f>>t.w.a>>t.w.b;assert(!zero(t.w));
   for(int d=0;d<3;d++){
    unsigned l,j0=0;f>>l;assert(l>0&&l<=m);
    while(l--){unsigned j;Q x;f>>j>>x.a>>x.b;assert(j>=j0&&j<m&&!zero(x));j0=j+1;t.v[d].push_back({j,x});}
   }
   for(auto [i,u]:t.v[0])pools[i].push_back({h,mul(u,t.w)});
  }
  string z;assert(!(f>>z));
  vector<Q> dense(m*m); vector<unsigned> touched; vector<bool> seen(m*m);
  uint64_t writes=0,live=0;
  for(unsigned i=0;i<m;i++){
   for(auto[h,u]:pools[i]){
    auto&t=T[h];for(auto[j,b]:t.v[1]){Q ub=mul(u,b);for(auto[l,c]:t.v[2]){
     unsigned p=j*m+l;if(!seen[p]){seen[p]=true;touched.push_back(p);}
     plusq(dense[p],mul(ub,c));writes++;
    }}
   }
   unsigned matches=0;
   for(unsigned p:touched){
    unsigned j=p/m,l=p%m;
    bool ok=(i%n==j/n&&j%n==l/n&&l%n==i/n);
    if(!(ok?one(dense[p]):zero(dense[p]))){cerr<<argv[q]<<" mismatch "<<i<<" "<<j<<" "<<l<<" "<<dense[p].a<<" "<<dense[p].b<<"\n";return 1;}
    matches+=ok;dense[p]={};seen[p]=false;
   }
   assert(matches==unsigned(n));live+=matches;touched.clear();
  }
  cout<<argv[q]<<" exact all "<<uint64_t(m)*m*m<<" coefficients; classical nonzeros "<<live<<" checked integer-pair updates "<<writes<<endl;
 }
}
