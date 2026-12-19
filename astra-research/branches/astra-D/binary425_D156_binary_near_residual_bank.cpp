#define main d113_internal_main
#include "binary425_D113_full_replacement_screen.cpp"
#undef main
#include <random>
#include <cmath>
#include <chrono>
int weight(const V&x){int w=0;for(auto u:x.a)w+=__builtin_popcountll(u);return w;}
int inside(const V&a,const V&b){int w=0;for(size_t i=0;i<a.a.size();i++)w+=__builtin_popcountll(a.a[i]&b.a[i]);return w;}
V syndrome(const vector<Term>&A,V target){for(auto t:A)target.add(te(t));return target;}
Term optimize_one(Term t,int a,const V&R,mt19937 &g,bool shake){
 uint32_t mask=0;int best=-999999,k0=0;
 int source=t[a];
 for(int j=0;j<D[a];j++){
  t[a]=1u<<j;V U=te(t);
  int d=2*inside(R,U)-weight(U);
  if(d>0||(d==0&&((source>>j)&1)&&(!shake||g()%3)))mask|=1u<<j;
  if(d>best){best=d;k0=j;}
 }
 if(!mask)mask=1u<<k0;
 t[a]=mask;return t;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<vector<Term>>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==33);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=uint32_t(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),budget=stoi(argv[3]),seed=stoi(argv[4]);mt19937 g(seed);
 V target;for(int i=0;i<4;i++)for(int j=0;j<2;j++)for(int k=0;k<5;k++)target.set(((i*2+j)*10+j*5+k)*20+k*4+i);
 auto t0=chrono::steady_clock::now();
 for(int s=lo;s<min(hi,n);s++){
   const auto&A=S[s];assert(syndrome(A,target).hi()<0);
   vector<pair<int,int>>drop;for(int j=0;j<33;j++)drop.push_back({weight(te(A[j])),j});sort(drop.begin(),drop.end());
   int absBest=9999;vector<Term>top;
   for(int z=0;z<min(20,int(drop.size()));z++){
    auto P=A;P.erase(P.begin()+drop[z].second);assert(P.size()==32);
    vector<Term>W=P,best=P;V Y=syndrome(W,target);int w=weight(Y),bw=w;
    for(int it=0;it<budget;it++){
      if(it%2048==2047){
       if(g()%3){W=best;Y=syndrome(W,target);w=bw;}else{W=P;Y=syndrome(W,target);w=weight(Y);}
      }
      int j=g()%32;Term t=W[j];V outside=Y^te(t);
      int a=g()%3;
      if(g()%5==0){
         int b=(a+1+g()%2)%3;
         uint32_t v=t[b]^(1u<<(g()%D[b]));
         if(v)t[b]=v;
         if(g()%5==0){v=t[b]^(1u<<(g()%D[b]));if(v)t[b]=v;}
      }
      t=optimize_one(t,a,outside,g,true);V Z=outside^te(t);int tw=weight(Z);
      int delta=tw-w;
      double temp=0.25+3.0*(2048-it%2048)/2048.0;
      if(delta<=0||g()%1000000<unsigned(exp(-delta/temp)*1000000.0)){
        W[j]=t;Y=Z;w=tw;
      }
      if(w<bw){bw=w;best=W;}
      if(w==0){
       assert(syndrome(W,target).hi()<0);
       cout<<"SUCCESS "<<s<<" drop "<<drop[z].second<<" steps "<<it<<" rank "<<W.size()<<endl;
       for(auto t:W)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";return 0;
      }
    }
    if(bw<=3){
      cout<<"APPROX "<<s<<" "<<drop[z].second<<" "<<bw<<" "<<best.size()<<endl;
      for(auto t:best)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
    }
    if(bw<absBest){absBest=bw;top=best;}
   }
   cout<<"source "<<s<<" minimum "<<absBest<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 return 0;
}
