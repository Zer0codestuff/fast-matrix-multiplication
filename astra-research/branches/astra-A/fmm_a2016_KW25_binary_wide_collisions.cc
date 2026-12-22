#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <unordered_map>
#include <algorithm>
#include <cassert>
using namespace std;
using ul=uint64_t;
using U=__uint128_t;
int top(U x){assert(x);ul h=x>>64;return h?127-__builtin_clzll(h):63-__builtin_clzll(x);}
struct Hash{size_t operator()(U x)const{return ul(x)*0xd6e8feb86659fd93ULL^ul(x>>64)*0xa0761d6478bd642fULL;}};
struct El{array<U,128>D{};int n=0;
 bool add(U x){while(x){int j=top(x);if(!D[j]){D[j]=x;++n;return true;}x^=D[j];}return false;}
 U rem(U x){for(int j=127;j>=0;j--)if(D[j]&&(x>>j&1))x^=D[j];return x;}
};
struct Flags{U p=0;vector<U>d;
 void add(U x){for(U a:d)if(x>>top(a)&1)x^=a;if(x){auto i=find_if(d.begin(),d.end(),[&](U a){return top(a)<top(x);});d.insert(i,x);}}
};
vector<U> span(const vector<U>&V){
 vector<U>S{0};for(U z:V){int h=S.size();for(int i=0;i<h;i++)S.push_back(z^S[i]);}return S;
}
int main(){
 int n,m,k,s;
 while(cin>>n>>m>>k>>s){
  if(m*k>=128||n>16||k>=16||m>=16||s<0||s>2)return 2;
  vector<U>V(n);El W,N;for(U &x:V){ul a,b;cin>>a>>b;x=U(a)|(U(b)<<64);W.add(x);}
  assert(W.n==n);
  const int R=(1<<k)-1;
  auto rank=[&](U x){
   int a=0,b=0;
   for(int i=0;i<m;i++){int v=(x>>(i*k))&R;if(!v)continue;
     if(!a)a=v;else if(v!=a){if(!b)b=v;else if(v!=b&&v!=(a^b))return 3;}
   }
   return b?2:a?1:0;
  };
  auto dyad=[&](int a,int b){U x=0;for(;a;a&=a-1)x^=U(b)<<(k*__builtin_ctz(a));return x;};
  auto S=span(V);
  int n1=0,r2=0,n2=0;
  vector<U>V2;
  vector<U>Native;
  for(U x:S)if(x){
   int r=rank(x);if(r==1){++n1;N.add(x);Native.push_back(x);}
   else if(r==2){++r2;V2.push_back(x);}
  }
  unordered_map<U,Flags,Hash>P;
  for(U x:V2){
   U d=N.rem(x);if(!d)continue;++n2;
   int c0=0,c1=0;for(int j=0;j<k;j++){int u=0;for(int i=0;i<m;i++)u|=int(x>>(i*k+j)&1)<<i;
    if(!u)continue;
    if(!c0)c0=u;else if(c0!=u){c1=u;break;}
   }
   int q0=0,q1=0;
   for(int j=0;j<k;j++){
    int u=0;for(int i=0;i<m;i++)u|=int(x>>(i*k+j)&1)<<i;
    q0|=((u==c0||u==(c0^c1))<<j);q1|=((u==c1||u==(c0^c1))<<j);
   }
   U v=dyad(c0,q0),w=dyad(c1,q1),z=dyad(c0,q0^q1);
   assert((v^w)==x);
   for(U y:{v,z,dyad(c1,q0^q1)}){
    U u=W.rem(y);assert(u);auto &F=P[u];F.add(d);if(!F.p)F.p=y;
   }
  }
  int need=n-N.n,heavy=0,large=0,planes=0,maxd=0,checks=0,winner=0;
  vector<U>K;
  vector<U>win;
  auto audit=[&](const vector<U>&L){
   vector<U> roots;
   for(U z:L){
    auto f=P.find(z);
    if(f!=P.end())roots.push_back(f->second.p);
    else for(U x:S)if(rank(x^z)==1){roots.push_back(x^z);break;}
   }
   El E;vector<U>list;
   auto take=[&](U x){if(E.add(x))list.push_back(x);};
   for(U x:Native)take(x);
   // Enumerate all actual pure dyads on the few shortlists, never lift
   // row-reduced differences as if they were candidate pure dyads.
   for(auto z:L)for(U x:S)if(rank(x^z)==1)take(x^z);
   if(E.n==n+(L.empty()?0:L.size()==1?1:2)){
    winner=1;win=list;
   }
  };
  for(auto &[z,f]:P){
   K.push_back(z);int e=f.d.size();maxd=max(maxd,e);if(e>=need-1)++heavy;
   if(s&&e>=need&&!winner){++checks;audit({z});}
  }
  if(!need)audit({});
  sort(K.begin(),K.end());
  if(s==2&&need>1)for(int i=0;i<(int)K.size()&&!winner;i++)for(int j=i+1;j<(int)K.size()&&!winner;j++){
   U x=K[i],y=K[j],z=x^y;
   auto f=P.find(z);if(f!=P.end()&&z<y)continue;
   ++planes;Flags e;
   for(U v:P.at(x).d)e.add(v);
   for(U v:P.at(y).d)e.add(v);
   if(f!=P.end())for(U v:f->second.d)e.add(v);
   large=max(large,(int)e.d.size());
   if((int)e.d.size()>=need-1){++checks;audit({x,y,z});}
  }
  int complete=!winner&&(need>0)&&(s<=1||(need>1&&heavy==0));
  cout<<n<<" "<<s<<" "<<n1<<" "<<N.n<<" "<<r2<<" "<<n2<<" "<<P.size()<<" "<<maxd<<" "<<planes<<" "<<large<<" "<<checks<<" "<<heavy<<" "<<winner<<" "<<complete<<'\n';
  for(U x:win)cout<<ul(x)<<" "<<ul(x>>64)<<'\n';
 }
}
