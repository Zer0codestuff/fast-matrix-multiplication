#define main restricted_quot_main_internal
#include "binary425_D134_restricted_flip_lift.cpp"
#undef main
#include <map>
#include <set>
#include <tuple>
using Q=pair<T,B>;
struct Packet {
 int saved=0, size=0;uint64_t nodes=0;bool cap=false;B removed=0;
 vector<pair<int,U>> add;
};
bool bit(B a,int i){return (a>>i)&1;}
int wt(B a){return __builtin_popcountll(a);}
int low(B a){return __builtin_ctzll(a);}
vector<V> standard(int h,int i,int j){
 vector<V>A(D[h]);
 for(int a=0;a<4;a++)for(int b=0;b<2;b++)for(int c=0;c<5;c++){
   T t{U(a*2+b),U(b*5+c),U(c*4+a)};A[t[h]].set(t[i]*D[j]+t[j]);
 }
 return A;
}
bool replay(const Alg&A){
 for(int h=0;h<3;h++){
   int i=(h+1)%3,j=(h+2)%3;auto V0=standard(h,i,j);
   for(auto t:A)for(U a=t[h];a;a&=a-1)V0[low(a)].add(dy(t[i],t[j],D[j]));
   for(auto x:V0)if(x.hi()>=0)return false;
 }
 return true;
}
Alg make_exact(Alg A){
 auto err=standard(2,0,1);
 for(auto t:A)for(U c=t[2];c;c&=c-1)err[low(c)].add(dy(t[0],t[1],D[1]));
 for(int j=0;j<D[2];j++)for(int q=0;q<80;q++)if(err[j].test(q))A.push_back({U(1)<<(q/D[1]),U(1)<<(q%D[1]),U(1)<<j});
 tidy(A);assert(replay(A));return A;
}
vector<Q> complete_dyads(const E& H,int h,int i,int j,const Alg&A){
 set<T> have;
 for(auto t:A){t[h]=0;have.insert(t);}
 array<array<V,20>,10>R{};
 for(int u=0;u<D[i];u++)for(int v=0;v<D[j];v++){V E0;E0.set(u*D[j]+v);R[u][v]=H.rem(E0);}
 vector<Q> Z;array<V,20>F{};
 U x=0;for(int g=1;g<(1<<D[i]);g++){
   int u=low(g);x^=U(1)<<u;E Y;vector<B>ker;
   for(int v=0;v<D[j];v++){
     F[v].add(R[u][v]);B b=0;if(!Y.solve(F[v],b))Y.add(F[v],B(1)<<v);else ker.push_back(b^(B(1)<<v));
   }
   vector<B>K(1);for(B b:ker){int k=K.size();for(int y=0;y<k;y++)K.push_back(K[y]^b);}
   for(B b:K)if(b){T t{};t[i]=x;t[j]=U(b);if(have.contains(t))continue;
      B c=0;assert(H.solve(dy(x,U(b),D[j]),c));Z.emplace_back(t,c);}
 }
 return Z;
}
Packet best_comp(const Alg&A,const vector<Q>&Ext,int h,const vector<int>&IDs,B slots,int limit,uint64_t cap){
 Packet best;best.size=IDs.size();const int n=IDs.size(),m=wt(slots);
 if(n>limit){best.cap=true;return best;}
 for(B mask=1;mask<(B(1)<<n);mask++){
   const int k=wt(mask);if(k+best.saved>=m)continue;
   vector<int>ids;for(B r=mask;r;r&=r-1)ids.push_back(IDs[low(r)]);
   map<pair<B,U>,B> grp; int touched_zero=0;
   for(B u=slots;u;u&=u-1){
     int l=low(u);B e=0;for(int b=0;b<k;b++)if(bit(Ext[ids[b]].second,l))e|=B(1)<<b;
     if(e){grp[{e,A[l][h]}]|=B(1)<<l; touched_zero+=A[l][h]==0;}
   }
   const int price=k+touched_zero;
   vector<tuple<B,U,B>> Z;
   map<B,int> M;
   for(auto [key,g]:grp){Z.emplace_back(key.first,key.second,g);M[key.first]=max(M[key.first],wt(g));}
   int upper=0;for(auto [e,w]:M)upper+=w;
   if(upper<=price+best.saved)continue;
   sort(Z.begin(),Z.end(),[](auto a,auto b){return wt(get<2>(a))>wt(get<2>(b));});
   vector<int> suffix(Z.size()+1);
   for(int z=int(Z.size())-1;z>=0;--z)suffix[z]=suffix[z+1]+wt(get<2>(Z[z]));
   array<pair<B,U>,36> P{};
   auto dfs=[&](auto&&self,int start,B gone)->void {
      if(++best.nodes>cap){best.cap=true;return;}
      int z=wt(gone),g=z-price;
      if(g>best.saved){
         best.saved=g;best.removed=gone;best.add.clear();
         array<U,36>sol{};
         for(int l=0;l<k;l++)if(P[l].first){
            U b=P[l].second;for(B v=P[l].first^(B(1)<<l);v;v&=v-1)b^=sol[low(v)];
            sol[l]=b;
         }
         for(int l=0;l<k;l++)best.add.emplace_back(ids[l],sol[l]);
      }
      if(start>=int(Z.size())||z+suffix[start]<=price+best.saved||upper<=price+best.saved)return;
      for(int l=start;l<int(Z.size());l++){
         if(z+suffix[l]<=price+best.saved)break;
         auto [a,b,t]=Z[l];int at=-1;
         while(a){int q=63-__builtin_clzll(a);if(!P[q].first){P[q]={a,b};at=q;break;}a^=P[q].first;b^=P[q].second;}
         if(!a&&b)continue;
         self(self,l+1,gone|t);
         if(at>=0)P[at]={};
         if(best.cap||upper<=price+best.saved)return;
      }
   };
   dfs(dfs,0,0);
   if(best.cap)return best;
 }
 return best;
}
Alg optimize(const Alg&A,int h,int maxext,uint64_t cap,int &extra,int &caps,uint64_t &nodes){
 int i=(h+1)%3,j=(h+2)%3;if(D[i]>D[j])swap(i,j);
 const auto M=standard(h,i,j);Alg P;E H;
 for(T t:A){
    V x=dy(t[i],t[j],D[j]);B tmp=0;
    if(H.solve(x,tmp))continue;
    H.add(x,B(1)<<P.size());t[h]=0;P.push_back(t);
 }
 for(int q=0;q<int(M.size());q++){
    B x=0;assert(H.solve(M[q],x));
    for(B p=x;p;p&=p-1)P[low(p)][h]|=U(1)<<q;
 }
 // If zero coefficient rows occur, they can be dropped when building the witness,
 // but remain legal additional support since all optimization is over the complete S.
 assert(replay(P));
 auto X=complete_dyads(H,h,i,j,P);extra=X.size();
 vector<int>par(P.size());for(int j=0;j<int(par.size());j++)par[j]=j;
 auto key=[&](int a){while(par[a]!=a)a=par[a];return a;};
 for(auto &[t,c]:X)for(B u=c;u;u&=u-1){int a=key(low(c)),b=key(low(u));if(a!=b)par[b]=a;}
 map<int,vector<int>>G;map<int,B>S;for(int j=0;j<int(X.size());j++)G[key(low(X[j].second))].push_back(j);
 for(int j=0;j<int(P.size());j++)S[key(j)]|=B(1)<<j;
 Alg Q0;
 for(auto &[q,ids]:G){
    auto z=best_comp(P,X,h,ids,S[q],maxext,cap);
    nodes+=z.nodes;caps+=z.cap;
    for(auto [i,b]:z.add)if(b){
      T x=X[i].first;x[h]=b;Q0.push_back(x);
      for(B p=X[i].second;p;p&=p-1)P[low(p)][h]^=b;
    }
    for(B p=z.removed;p;p&=p-1)assert(P[low(p)][h]==0);
 }
 for(auto t:P)if(t[h])Q0.push_back(t);
 tidy(Q0);assert(replay(Q0));
 return Q0;
}
#ifndef D161_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),maxext=stoi(argv[3]);long long caps=0,checked=0;uint64_t nodes=0;auto t0=chrono::steady_clock::now();
 auto witness=[](int i,int h,const Alg&A){cout<<(A.size()<=32?"SUCCESS ":"NEW33 ")<<i<<" "<<h<<" "<<A.size()<<endl;for(auto t:A)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';};
 for(int i=lo;i<min(hi,n);i++){
   auto A=make_exact(S[i]);if(A.size()<=33)witness(i,-1,A);if(A.size()<=32)return 0;
   for(int h=0;h<3;h++){
     int e=0,c=0;auto O=optimize(A,h,maxext,40000,e,c,nodes);
     cout<<"replay "<<i<<' '<<h<<" seed_rank "<<A.size()<<" output "<<O.size()<<" extra "<<e<<" caps "<<c<<" nodes "<<nodes<<endl;
     caps+=c;++checked;
     if(O.size()<=33)witness(i,h,O);
     if(O.size()<=32)return 0;
   }
 }
 cout<<"NO_WITNESS checked "<<checked<<" caps "<<caps<<" nodes "<<nodes<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
#endif
