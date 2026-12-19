#define D197_LIBRARY
#include "binary425_D197_one_color_partial_bridge_search.cpp"
#include "binary425_D206_two_extra_terms_one_color.hpp"
struct Gauge5 {
 array<U,5> g{};array<U,32> inv{};array<U,32> trans{};
 Gauge5(U v){
  E tmp;int r=0;
  for(U x=1;x<32;x++)if(!__builtin_parity(v&x)){
    V p;p.a[0]=x;B y=0;if(!tmp.solve(p,y)){tmp.add(p);g[r++]=x;}
  }
  assert(r==4);g[4]=U(1)<<low(v);
  for(U x=0;x<32;x++){
    U p=0,q=0;for(int j=0;j<5;j++)if((x>>j)&1)p^=g[j];inv[p]=x;
    for(int j=0;j<5;j++)q|=U(__builtin_parity(g[j]&x))<<j;trans[x]=q;
  }
 }
 T cut(T t,U u)const {
   const U c=u==1?2:u==2?1:3,d=1u<<low(u);
   U Q[4]{0,0,0,0};Q[c]=1;Q[d]=2;Q[c^d]=3;
   U a=0,b=0,w=0;
   for(int i=0;i<4;i++)a|=Q[(t[0]>>(2*i))&3]<<(2*i);
   U b0=trans[t[1]&31],b1=trans[t[1]>>5];
   b=((c&1?b0:0)^(c&2?b1:0))|(((d&1?b0:0)^(d&2?b1:0))<<5);b&=~(1u<<9);
   for(int i=0;i<4;i++){U v=0;for(int k=0;k<5;k++)v|=((t[2]>>(4*k+i))&1)<<k;
     U h=inv[v];for(int j=0;j<5;j++)w|=((h>>j)&1)<<(4*j+i);}
   return {a,b,w};
 }
};
U tr(U c,int a,int b){
 U z=0;for(int i=0;i<a;i++)for(int j=0;j<b;j++)z|=((c>>(i*b+j))&1)<<(j*a+i);return z;
}
#include "binary425_D211_ancestral_two_extra.hpp"
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,id=0,lo=stoi(argv[1]),hi=stoi(argv[2]),emit=stoi(argv[3]),max_two=stoi(argv[4]);
 string l;map<int,int>C;set<Alg>Seen;int two_checked=0,unique=0;
 vector<Gauge5>G;for(U v=1;v<32;v++)G.emplace_back(v);
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   istringstream L0(l);string q;int seed,a,b,c,r;L0>>q>>seed>>a>>b>>c>>r;assert(r==33);
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={tr(a,2,4),tr(c,5,2),tr(b,4,5)};}
   int i=id++;if(i<lo)continue;if(i>=hi)break;
   ++n;
   unordered_set<U>opts;
   auto add=[&](U x){U a=x&31,b=x>>5;if((a||b)&&(!a||!b||a==b))opts.insert(x);};
   for(int i=0;i<33;i++){
      add(T[i][1]);for(int j=0;j<i;j++)if(T[i][0]==T[j][0]||T[i][2]==T[j][2])add(T[i][1]^T[j][1]);
   }
   for(U x:opts){
      U z=1u<<low(x);Alg Q=T;for(auto&t:Q)if(t[1]&z)t[1]^=x;tidy(Q);
      ++C[Q.size()];if(Q.size()!=30)continue;
      U v=(x&31)?(x&31):(x>>5),u=(x&31?1:0)|(x>>5?2:0);
      Alg A;for(auto t:T)A.push_back(G[v-1].cut(t,u));tidy(A);
      assert(A.size()==Q.size()&&exact_partial(A));sort(A.begin(),A.end());
      if(!Seen.insert(A).second)continue;
      ++unique;
      Alg O;
      Alg R;for(auto u0:T)R.push_back(G[v-1].cut(u0,u));
      bool hit=false;
      int dim=0;
      if(two_checked<max_two){++two_checked;hit=ancestral_two(A,R,O,dim);}
      if(hit)cout<<"ancestral_rank "<<dim<<endl;
      if(hit){cout<<"SUCCESS "<<i<<' '<<x<<" rank "<<O.size()<<endl;for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;}
      if(unique<=emit){cout<<"PARTIAL "<<i<<' '<<v<<' '<<u<<' '<<A.size()<<'\n';for(auto t:A)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';}
   }
   if(n%1000==0)cout<<"progress "<<i<<" unique "<<unique<<" two_checked "<<two_checked<<endl;
 }
 cout<<"SUMMARY inputs "<<n<<" unique "<<unique<<" two_checked "<<two_checked<<endl;
 for(auto [r,c]:C)cout<<r<<' '<<c<<endl;
}
