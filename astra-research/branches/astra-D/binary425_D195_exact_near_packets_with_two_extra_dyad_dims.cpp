#define D161_LIBRARY
#include "binary425_D161_near_residual_pairspan_recovery.cpp"
#include <unordered_map>
struct Hash {size_t operator()(const array<B,4>&a)const {B x=0;for(auto u:a)x=mix(x^u);return x;}};
bool factor(V p,int d,int n,U&a,U&b){
 a=b=0;
 for(int i=0;i<d;i++){
    U v=0;for(int j=0;j<n;j++)if(p.test(i*n+j))v|=1u<<j;
    if(v){if(b&&b!=v)return false;b=v;a|=1u<<i;}
 }
 return a&&b;
}
bool residual(const Alg& A,T&err){
 auto M=standard(2,0,1);
 for(auto t:A)for(U s=t[2];s;s&=s-1)M[low(s)].add(dy(t[0],t[1],10));
 err[2]=0;V e;for(int k=0;k<20;k++)if(M[k].hi()>=0){
    if(err[2]&&e.a!=M[k].a)return false;
    if(!err[2])e=M[k];err[2]|=1u<<k;
 }
 return err[2]&&factor(e,8,10,err[0],err[1]);
}
vector<U> supports(const vector<V>& S,V target,int k){
 unordered_map<array<B,4>,vector<U>,Hash> table;
 auto insert=[&](auto&&self,int s,int left,U m,V v)->void{
    table[v.a].push_back(m);if(!left)return;
    for(int j=s;j<16;j++)self(self,j+1,left-1,m|(1u<<j),v^S[j]);
 };
 insert(insert,0,k,0,{});
 unordered_set<U> Q;
 auto leaves=[&](auto&&self,int s,int left,U m,V v)->void{
    for(int a=0;a<2;a++){
       V r=a?v^target:v;auto f=table.find(r.a);
       if(f!=table.end())for(U z:f->second)if((m||z)&&wt(z)<=left)Q.insert(m|z);
    }
    if(!left)return;for(int j=s;j<32;j++)self(self,j+1,left-1,m|(1u<<j),v^S[j]);
 };
 leaves(leaves,16,k,0,{});return vector<U>(Q.begin(),Q.end());
}
#include "binary425_D195_compact_dyad_span_extension.hpp"
int solve(const Alg&A,T err,U m,Alg&O,array<int,3>&r,int maxr){
 Alg S;for(U u=m;u;u&=u-1)S.push_back(A[low(u)]);
 S.push_back(err);
 for(int h:{2,0,1}){
    int i=(h+1)%3,j=(h+2)%3;vector<V>C(D[h]);
    for(auto t:S){V a=dy(t[i],t[j],D[j]);for(U u=t[h];u;u&=u-1)C[low(u)].add(a);}
    E G;for(V x:C)G.add(x);
    r[h]=G.Q.size();if(r[h]>maxr)return 0;
    if(r[h]<maxr)continue;
    int k=r[h];E L;vector<V>Y{V{}};for(auto d:G.Q){int n=Y.size();for(int i=0;i<n;i++)Y.push_back(Y[i]^d);}
    Alg K;
    for(unsigned a=1;a<Y.size();a++){
      V w=Y[a];B d=0;if(L.solve(w,d))continue;
      U x,y;if(!factor(w,D[i],D[j],x,y))continue;
      L.add(w,B(1)<<K.size());T t{};t[i]=x;t[j]=y;K.push_back(t);
      if(int(K.size())==k)break;
    }
    if(int(K.size())<k)return 1;
    for(int u=0;u<D[h];u++){
      B d=0;assert(L.solve(C[u],d));for(B s=d;s;s&=s-1)K[low(s)][h]|=1u<<u;
    }
    O=K;for(int i=0;i<32;i++)if(!(m>>i&1))O.push_back(A[i]);
    assert(O.size()==32&&replay(O));return 2;
 }
 int h=max_element(r.begin(),r.end())-r.begin();
 if(r[h]>=maxr-2){
    Alg K;if(!compact_extension(S,maxr,h,r[h],K))return 1;
    O=K;for(int i=0;i<32;i++)if(!(m>>i&1))O.push_back(A[i]);
    assert(O.size()<=32&&replay(O));return 2;
 }
 return 3;
}
int main(int argc,char **argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),k=stoi(argv[3]),emit=stoi(argv[4]);assert(k>=2&&k<=8);
 uint64_t checked=0;array<uint64_t,4> count{};
 for(int i=lo;i<min(n,hi);i++){
   const auto&A=S[i];T err;if(!residual(A,err))continue;
   vector<V>C,A2;for(auto t:A){V w;w.a[0]=t[2];C.push_back(w);A2.push_back(dy(t[0],t[1],10));}
   V ce;ce.a[0]=err[2];
   vector<U> Ca=supports(C,ce,k),Ab=supports(A2,dy(err[0],err[1],10),k);
   Ca.insert(Ca.end(),Ab.begin(),Ab.end());
   sort(Ca.begin(),Ca.end(),[](U a,U b){return wt(a)==wt(b)?a<b:wt(a)<wt(b);});
   unordered_set<U> minima,prob;
   for(U q:Ca){
      bool fine=true;for(U t=q;t;t=(t-1)&q)if(minima.contains(t)){fine=false;break;}
      if(fine)minima.insert(q);
   }
   auto up=[&](auto&&self,U cand,U cur,int left)->void {
      if(!left){prob.insert(cur);return;}
      if(wt(cand)<left)return;
      for(U z=cand;z;z&=z-1){U a=z&-z;self(self,z^a,cur|a,left-1);}
   };
   for(U s:minima)up(up,~s,s,k-wt(s));
   int loose=0;
   for(U m:prob){
      array<int,3>r{};Alg O;int z=solve(A,err,m,O,r,k);
      count[z]++;checked++;
      if(z==2){
         cout<<"SUCCESS "<<i<<' '<<m<<' '<<O.size()<<endl;
         for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;
      }
      if(z==3&&loose++<emit)cout<<"LOOSE "<<i<<' '<<m<<' '<<r[0]<<' '<<r[1]<<' '<<r[2]<<'\n';
   }
   cout<<"clock "<<i<<" min "<<minima.size()<<" candidate "<<prob.size()<<" loose "<<loose<<" checked "<<checked<<endl;
 }
 cout<<"SUMMARY k "<<k<<" flattening "<<count[0]<<" dyad_span "<<count[1]<<" unresolved "<<count[3]<<endl;
}
