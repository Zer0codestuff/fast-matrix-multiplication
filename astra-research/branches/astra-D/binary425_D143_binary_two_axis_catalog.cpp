#define main restricted_quot_main_internal
#include "binary425_D134_restricted_flip_lift.cpp"
#undef main
struct Src {array<int,3>d;vector<array<B,3>>A;};
struct Flag{
 int n,m;U l,g;vector<U>P;vector<U>L;B dead=0;vector<B>joint;
 Flag(int dim,U a,U b):n(dim),m(dim-1),l(a),g(b),L(1u<<dim),joint(1u<<dim){
  array<U,8>T{};
  for(U x=1;x<(1u<<n);x++)if(!__builtin_parity(x&l)){
    U y=x;while(y){int j=31-__builtin_clz(y);if(!T[j]){T[j]=y;P.push_back(x);break;}y^=T[j];}
  }
  assert(int(P.size())==m);vector<U>M=P;M.push_back(g);
  for(U x=1;x<(1u<<n);x++){
    U z=0;for(int j=0;j<n;j++)if((x>>j)&1)z^=M[j];
    L[z]=x&((1u<<m)-1);
  }
 }
};
B convert(B z,int a,int b,const Flag*left,const Flag*right){
  B out=0;int p=(left?left->m:a),q=(right?right->m:b);
  for(int j=0;j<q;j++){
    U mask=right?right->P[j]:U(1)<<j,vec=0;
    for(int k=0;k<a;k++)vec|=U(__builtin_parity(unsigned(z>>(k*b))&mask))<<k;
    if(left)vec=left->L[vec];
    while(vec){int i=__builtin_ctz(vec);vec&=vec-1;out|=B(1)<<(i*q+j);}
  }
  return out;
}
vector<Flag> allflags(const Src&S,int axis,bool right_joint){
 int n=S.d[axis];vector<Flag>A;
 for(U l=1;l<(1u<<n);l++)for(U g=1;g<(1u<<n);g++)if(__builtin_parity(l&g)){
  A.emplace_back(n,l,g);auto&F=A.back();int pred=(axis+2)%3,succ=(axis+1)%3;
  F.joint.assign(1u<<S.d[pred],0);
  for(unsigned r=0;r<S.A.size();r++){
   auto t=S.A[r];
   B x=convert(t[axis],n,S.d[succ],&F,nullptr),y=convert(t[pred],S.d[pred],n,nullptr,&F);
   if(!x||!y)F.dead|=B(1)<<r;
   if(right_joint && y){
     U p=0;bool ok=true;
     for(int j=0;j<F.m;j++){
       U b=0;for(int i=0;i<S.d[pred];i++)b|=U((y>>(i*F.m+j))&1)<<i;
       if(b){if(p&&p!=b){ok=false;break;}p=b;}
     }
     if(ok&&p)F.joint[p]|=B(1)<<r;
   }
  }
 }
 return A;
}
B H2(const Alg&A){B y=0;for(auto t:A)y+=mix(B(t[0])+(B(t[1])<<8)+(B(t[2])<<28));return y;}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n;cin>>n;vector<Src>S(n);
 for(auto &X:S){int r;cin>>X.d[0]>>X.d[1]>>X.d[2]>>r;X.A.resize(r);for(auto&t:X.A)cin>>t[0]>>t[1]>>t[2];}
 assert(cin);array<int,3>dst{2,4,5};int lo=stoi(argv[1]),hi=stoi(argv[2]),target_raw=stoi(argv[3]),nsearch=stoi(argv[4]);mt19937 rng(14302026);
 vector<array<int,3>>Opt;unordered_set<B>seen,emit;
 for(int k=lo;k<min(hi,n);k++){
  const auto&s=S[k];int hL=-1,hR=-1,r=s.A.size();assert(r<64);
  for(int j=0;j<3;j++)if(s.d[j]>dst[j]&&s.d[(j+1)%3]>dst[(j+1)%3]){hL=j;hR=(j+1)%3;}
  assert(hL>=0&&s.d[hL]==dst[hL]+1&&s.d[hR]==dst[hR]+1);
  auto L=allflags(s,hL,false),R=allflags(s,hR,true);
  int best=target_raw+1,scouts=0,neutral=0;uint64_t tests=0,cand=0;auto t0=chrono::steady_clock::now();
  auto emit_terms=[&](Alg A,int u,int v,int raw){
    tidy(A);if(A.size()<best)best=A.size();
    if(A.size()<=33&&emit.insert(H2(A)).second){
     cout<<(A.size()<=32?"SUCCESS ":"NEUTRAL ")<<k<<" "<<u<<" "<<v<<" "<<raw<<" "<<A.size()<<endl;
     for(auto t:A)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";++neutral;
     if(A.size()<=32)return true;
    }
    if(A.size()>34||!seen.insert(H2(A)).second||scouts>=nsearch)return false;
    ++scouts;const auto initial=A;
    for(int j=0;j<2000;j++){
      if(j%256==255)A=initial;
      if(!moves(A,Opt))break;
      flip(A,Opt[rng()%Opt.size()],rng()&1);
      if(A.size()<=33){
       if(emit.insert(H2(A)).second){
         cout<<(A.size()<=32?"SUCCESS ":"NEUTRAL ")<<k<<" "<<u<<" "<<v<<" "<<raw<<" "<<A.size()<<endl;
         for(auto t:A)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";++neutral;
         if(A.size()<=32)return true;
       }
       if(A.size()<initial.size())break;
      }
    }
    return false;
  };
  for(int i=0;i<int(L.size());i++)for(int j=0;j<int(R.size());j++){
    const auto&P=L[i];const auto&Q=R[j];
    B mask=P.dead|Q.dead|Q.joint[P.g];int n=r-__builtin_popcountll(mask);++tests;
    if(n>target_raw)continue;
    ++cand;
    array<const Flag*,3> M{};M[hL]=&P;M[hR]=&Q;
    Alg C;
    for(int i0=0;i0<r;i0++){
      auto t=s.A[i0];T g{};
      for(int l=0;l<3;l++)g[l]=U(convert(t[l],s.d[l],s.d[(l+1)%3],M[l],M[(l+1)%3]));
      bool alive=(g[0]&&g[1]&&g[2]);assert(alive==!((mask>>i0)&1));
      if(alive)C.push_back(g);
    }
    assert(int(C.size())==n);
    if(emit_terms(C,i,j,n))return 0;
  }
  cout<<"source "<<k<<" axes "<<hL<<"/"<<hR<<" flags "<<tests<<" feasible_flags "<<cand<<" best_after_tidy "<<best<<" flip_seeds "<<scouts<<" neutral "<<neutral<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
}
