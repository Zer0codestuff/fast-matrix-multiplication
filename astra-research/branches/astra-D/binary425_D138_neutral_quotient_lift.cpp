// Simultaneously quotient up to three directions of one MM factor leg and lift the missing slices.
#define main codim_one_original_main
#include "binary425_D134_restricted_flip_lift.cpp"
#undef main
#include <map>
#include <set>
struct Multi {
 int h,i,j;vector<U>g;vector<V> miss;Alg seed;vector<array<int,3>> ms;
 Multi(const Alg&A,int h_,vector<U>g_):h(h_),g(g_),miss(g.size()){
  i=(h+1)%3;j=(h+2)%3;if(D[i]>D[j])swap(i,j);
  for(T t:A){
   auto v=dy(t[i],t[j],D[j]);
   for(unsigned k=0;k<g.size();k++){
    int p=31-__builtin_clz(g[k]);
    if((t[h]>>p)&1){t[h]^=g[k];miss[k].add(v);}
   }
   if(t[h])seed.push_back(t);
  }
  tidy(seed);moves(seed,ms);
 }
};
vector<U> canonical(vector<U> G){
 array<U,20>P{};
 for(U x:G)while(x){int k=31-__builtin_clz(x);if(!P[k]){P[k]=x;break;}x^=P[k];}
 for(int i=0;i<20;i++)if(P[i])
   for(int j=i+1;j<20;j++)if((P[j]>>i)&1)P[j]^=P[i];
 vector<U>V;for(int i=19;i>=0;i--)if(P[i])V.push_back(P[i]);return V;
}
bool map_rank1(V M,const E&e,const array<array<V,20>,10>&W,int d,int n,U&a,U&b){
 array<V,20>L{};a=0;
 for(int k=1;k<(1<<d);k++){
  int j=__builtin_ctz(unsigned(k));a^=U(1)<<j;
  E QS;for(int l=0;l<n;l++){L[l].add(W[j][l]);QS.add(L[l],B(1)<<l);}
  B h=0;if(!QS.solve(M,h))continue;
  b=U(h);return true;
 }
 return false;
}
#include "binary425_D136_min_rank_affine_slices.hpp"
int lift_target=32;
bool mlift(const Alg&A,const Multi&Q,Alg&O,bool deep){
 int n=A.size(),budget=lift_target-n;if(budget<0)return false;E e;
 for(int k=0;k<n;k++)e.add(dy(A[k][Q.i],A[k][Q.j],D[Q.j]),B(1)<<k);
 E residual;vector<V>R;for(V x:Q.miss){V y=e.rem(x);R.push_back(y);residual.add(y);}
 int d=residual.Q.size();if(d>budget)return false;
 vector<V>New;Alg Lift;
 if(d&&!deep)return false;
 if(d){
  array<array<V,20>,10> W{};
  for(int i=0;i<D[Q.i];i++)for(int j=0;j<D[Q.j];j++){
    V x;x.set(i*D[Q.j]+j);W[i][j]=e.rem(x);
  }
  // Quotient images of the new dyads may be limited to residual span when d exactly equals budget.
  vector<V>C(1);E L;
  for(V x:residual.Q){
   int r=C.size();
   for(int j=0;j<r;j++)C.push_back(C[j]^x);
  }
  for(unsigned k=1;k<C.size();k++){
   B s=0;if(L.solve(C[k],s))continue;
   U a,b;
   if(!map_rank1(C[k],e,W,D[Q.i],D[Q.j],a,b))continue;
   L.add(C[k]);T t{};t[Q.i]=a;t[Q.j]=b;Lift.push_back(t);New.push_back(dy(a,b,D[Q.j]));
   if(int(Lift.size())==d)break;
  }
  if(int(Lift.size())<d && n<=lift_target-3){
    Lift.clear();New.clear();
    vector<Mat>H;for(auto u:A)H.push_back(matrix(dy(u[Q.i],u[Q.j],D[Q.j]),D[Q.i],D[Q.j]));
    struct RC {int k,rank;Mat M;};
    vector<RC>BB;
    for(unsigned k=1;k<(1u<<R.size());k++){
      V X,Y;for(unsigned i=0;i<R.size();i++)if((k>>i)&1){X.add(Q.miss[i]);Y.add(R[i]);}
      if(Y.hi()<0)continue;
      int goal=max(1,budget/d-1);Mat a=matrix(X,D[Q.i],D[Q.j]),b=matrix(Y,D[Q.i],D[Q.j]);
      if(mrank(b,D[Q.i])<mrank(a,D[Q.i]))a=b;
      a=improve(a,H,D[Q.i],goal,unsigned(scheme_hash(A)^(k*10313)),10,true);
      BB.push_back({int(k),mrank(a,D[Q.i]),a});
    }
    sort(BB.begin(),BB.end(),[](const RC& a,const RC& b){return (a.rank) < (b.rank);});
    E K;
    for(auto r:BB){
      V v;for(unsigned i=0;i<R.size();i++)if((r.k>>i)&1)v.add(R[i]);
      B s0=0;if(K.solve(v,s0))continue;
      K.add(v);
      auto W0=mdecomp(r.M,D[Q.i]);assert(int(W0.size())==r.rank);
      for(auto [i,j]:W0){T t{};t[Q.i]=i;t[Q.j]=j;Lift.push_back(t);New.push_back(dy(i,j,D[Q.j]));}
      if(n+int(Lift.size())>lift_target)return false;
      if(int(K.Q.size())==d)break;
    }
    if(int(K.Q.size())<d)return false;
  } else if(int(Lift.size())<d)return false;
 }
 for(unsigned i=0;i<New.size();i++)e.add(New[i],B(1)<<(n+i));
 O=A;O.insert(O.end(),Lift.begin(),Lift.end());
 for(unsigned i=0;i<Q.g.size();i++){
    B s=0;assert(e.solve(Q.miss[i],s));
    for(unsigned j=0;j<O.size();j++)if((s>>j)&1)O[j][Q.h]^=Q.g[i];
 }
 return true;
}
#include "binary425_D137_shared_three_repair.hpp"
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==33);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int sol=stoi(argv[1]),budget=stoi(argv[2]),limit=stoi(argv[3]),rng=stoi(argv[4]),dim=stoi(argv[5]);auto A=S[sol];vector<Multi>C;
 for(int h=0;h<3;h++){
  set<U>K;for(auto t:A)K.insert(t[h]);vector<U>L(K.begin(),K.end());set<vector<U>>Seen;
  auto add=[&](vector<U>Z){
    Z=canonical(Z);
    if(int(Z.size())==dim&&Seen.insert(Z).second)C.emplace_back(A,h,Z);
  };
  if(dim<=2){
    for(size_t i=0;i<L.size();i++)if(dim==1)add({L[i]});else for(size_t j=i+1;j<L.size();j++)add({L[i],L[j]});
  }else if(dim==3){
    for(size_t i=0;i<L.size();i++)for(size_t j=i+1;j<L.size();j++)for(size_t k=j+1;k<L.size();k++)add({L[i],L[j],L[k]});
  }else assert(false);
 }
 sort(C.begin(),C.end(),[](const Multi &a,const Multi&b){
   if(a.seed.size()!=b.seed.size())return a.seed.size()<b.seed.size();
   return a.ms.size()>b.ms.size();
 });
 cout<<"charts total "<<C.size()<<" codim "<<dim<<endl;
 mt19937 gen(rng);vector<array<int,3>>opt;auto start=chrono::steady_clock::now();
 vector<T>W;unordered_set<B>neutral;neutral.insert(scheme_hash(A));
 for(int k=0;k<min(limit,int(C.size()));k++){
  Multi&J=C[k];Alg T=J.seed,best=T;int minRank=T.size(),un=0,steps=0,saved=0;unordered_set<B>seen;
  for(int j=0;j<=budget;j++){
   B key=scheme_hash(T);if(seen.insert(key).second){
    ++un;bool deep=(j==0||T.size()<int(best.size())||(j%128==0));
    if(mlift(T,J,W,deep)||((j%2048==0 || T.size()<int(best.size()))&&shared_three(T,J,W,18,unsigned(gen())))){
     cout<<"SUCCESS "<<sol<<" "<<k<<" axis "<<J.h<<" partial "<<T.size()<<" rank "<<W.size()<<" step "<<j<<endl;
     for(auto q:W)cout<<q[0]<<" "<<q[1]<<" "<<q[2]<<"\n";return 0;
    }
    if(saved<6&&(j==0||j%193==0||T.size()<int(best.size()))){
      lift_target=33;
      bool ok=mlift(T,J,W,true);
      lift_target=32;
      if(ok){
       tidy(W);
       if(W.size()<=32){
        cout<<"SUCCESS "<<sol<<" "<<k<<" axis "<<J.h<<" partial "<<T.size()<<" rank "<<W.size()<<" step "<<j<<endl;
        for(auto q:W)cout<<q[0]<<" "<<q[1]<<" "<<q[2]<<"\n";return 0;
       }
       B s=scheme_hash(W);
       if(neutral.insert(s).second){
        ++saved;cout<<"NEUTRAL "<<sol<<" "<<k<<" "<<J.h<<" "<<T.size()<<" "<<W.size()<<" "<<j<<" "<<s<<endl;
        for(auto q:W)cout<<q[0]<<" "<<q[1]<<" "<<q[2]<<"\n";
       }
      }
    }
   }
   if(int(T.size())<minRank){minRank=T.size();best=T;}
   if(j%512==511)T=best;
   if(!moves(T,opt)){T=best;if(!moves(T,opt))break;}
   flip(T,opt[gen()%opt.size()],gen()&1);steps++;
  }
  cout<<"chart "<<k<<" axis "<<J.h<<" dirs";for(auto g:J.g)cout<<" "<<g;cout<<" init "<<J.seed.size()<<" min "<<minRank<<" start_moves "<<J.ms.size()<<" distinct "<<un<<" steps "<<steps<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
}
