#include "binary425_D151_single_axis_helpers.hpp"
struct Keep{
 vector<U> basis;B inbound=0;vector<__uint128_t> image;
};
struct Vertex {
 int h,q,n;vector<Plane>P;vector<Keep>K;vector<B>deadout;vector<__uint128_t>masks;vector<vector<int>>KforG,GforK;
 Vertex(const Rsrc&S,int h_,int k):h(h_),q(k),n(S.d[h]){
  Plane A{};A.k=q;gens(n,q,0,-1,A,P);K.resize(P.size());deadout.resize(P.size());masks.resize(P.size());
  KforG.resize(P.size());GforK.resize(P.size());
  int prev=(h+2)%3,next=(h+1)%3;
  for(size_t u=0;u<P.size();u++){
    auto E=P[u];__uint128_t mask=0;for(int z=1;z<(1<<n);z++)if(inside(E,U(z)))mask|=__uint128_t(1)<<(z-1);masks[u]=mask;
    array<U,8>T{};
    for(int z=1;z<(1<<n);z++){
      bool ok=true;for(int j=0;j<E.k;j++)if(__builtin_parity(unsigned(z)&E.rows[j])){ok=false;break;}
      if(!ok)continue;
      U x=z;while(x){int j=31-__builtin_clz(x);if(!T[j]){T[j]=x;K[u].basis.push_back(U(z));break;}x^=T[j];}
    }
    assert(int(K[u].basis.size())==n-q);K[u].image.resize(S.T.size());
    for(unsigned t=0;t<S.T.size();t++){
      B a=S.T[t][prev],b=S.T[t][h]; bool in=true,out=true;
      for(int i=0;i<S.d[prev];i++)if(!inside(E,U((a>>(i*n))&((1u<<n)-1)))){in=false;break;}
      if(in)K[u].inbound|=B(1)<<t;
      for(int i=0;i<S.d[next];i++){
       U v=0;for(int j=0;j<n;j++)v|=U((b>>(j*S.d[next]+i))&1)<<j;if(!inside(E,v)){out=false;break;}
      }
      if(out)deadout[u]|=B(1)<<t;
      // Image of the incoming factor on retained input directions, dimension one/two only.
      vector<U>span{0};bool high=false;
      for(U v:K[u].basis){
       U y=0;for(int i=0;i<S.d[prev];i++)y|=U(__builtin_parity(U(a>>(i*n))&v))<<i;
       if(find(span.begin(),span.end(),y)==span.end()){
        if(span.size()==4){high=true;break;}
        int c=span.size();for(int j=0;j<c;j++)span.push_back(span[j]^y);
       }
      }
      if(!high)for(U y:span)if(y)K[u].image[t]|=__uint128_t(1)<<(y-1);
    }
  }
  for(size_t i=0;i<P.size();i++)for(size_t j=0;j<P.size();j++)if(complement(P[i],P[j])){
   KforG[j].push_back(i);GforK[i].push_back(j);
  }
  for(auto& R:KforG)sort(R.begin(),R.end(),[&](int a,int b){return __builtin_popcountll(K[a].inbound)>__builtin_popcountll(K[b].inbound);});
  for(auto& R:GforK)sort(R.begin(),R.end(),[&](int a,int b){return __builtin_popcountll(deadout[a])>__builtin_popcountll(deadout[b]);});
 }
};
vector<U> coords(const vector<U>&P,const Plane&G,int n){
 vector<U>B=P;for(int j=0;j<G.k;j++)B.push_back(G.rows[j]);assert(int(B.size())==n);
 vector<U>C(1u<<n);
 for(U u=1;u<(1u<<n);u++){
   U y=0;for(int j=0;j<n;j++)if((u>>j)&1)y^=B[j];
   assert(y&&C[y]==0);C[y]=u&((1u<<P.size())-1);
 }
 return C;
}
Alg project2(const Rsrc&S,const Vertex&L,const Vertex&R,int li,int lg,int ri,int rg,B deaths){
 array<vector<U>,3>P,C;array<int,3>d=S.d;
 P[L.h]=L.K[li].basis;P[R.h]=R.K[ri].basis;C[L.h]=coords(P[L.h],L.P[lg],L.n);C[R.h]=coords(P[R.h],R.P[rg],R.n);
 d[L.h]-=L.q;d[R.h]-=R.q;
 Alg A;
 for(unsigned row=0;row<S.T.size();row++){
  T v{};auto t=S.T[row];
  for(int h=0;h<3;h++){
   int u=(h+1)%3;
   for(int j=0;j<d[u];j++){
    U p=P[u].empty()?U(1)<<j:P[u][j],a=0;
    for(int i=0;i<S.d[h];i++)a|=U(__builtin_parity(U(t[h]>>(i*S.d[u]))&p))<<i;
    if(!C[h].empty())a=C[h][a];
    while(a){int i=__builtin_ctz(a);a&=a-1;v[h]|=U(1)<<(i*d[u]+j);}
   }
  }
  bool ok=v[0]&&v[1]&&v[2];
  assert(ok==!((deaths>>row)&1));
  if(ok)A.push_back(v);
 }
 return A;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n;cin>>n;vector<Rsrc>S(n);
 for(auto &X:S){int r;cin>>X.d[0]>>X.d[1]>>X.d[2]>>r;X.T.resize(r);for(auto&t:X.T)cin>>t[0]>>t[1]>>t[2];}
 assert(cin);array<int,3>dst{2,4,5};int lo=stoi(argv[1]),hi=stoi(argv[2]),target_raw=stoi(argv[3]),nsearch=stoi(argv[4]);mt19937 rng(15102026);
 vector<array<int,3>>Opt;unordered_set<B>seen,emit;
 for(int k=lo;k<min(hi,n);k++){
  const auto&s=S[k];int hL=-1,hR=-1,r=s.T.size();assert(r<=64);
  for(int j=0;j<3;j++)if(s.d[j]>dst[j]&&s.d[(j+1)%3]>dst[(j+1)%3]){hL=j;hR=(j+1)%3;}
  assert(hL>=0);int qL=s.d[hL]-dst[hL],qR=s.d[hR]-dst[hR];assert(qL+qR==3&&qL>=1&&qR>=1);
  auto t0=chrono::steady_clock::now();Vertex L(s,hL,qL),R(s,hR,qR);
  int best=target_raw+1,scouts=0,neutral=0;uint64_t tests=0,cand=0;
  auto emit_terms=[&](Alg A,int u,int v,int raw){
    tidy(A);if(A.size()<best)best=A.size();
    if(A.size()<=33&&emit.insert(catalog_hash(A)).second){
     cout<<(A.size()<=32?"SUCCESS ":"NEUTRAL ")<<k<<" "<<u<<" "<<v<<" "<<raw<<" "<<A.size()<<endl;
     for(auto t:A)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";++neutral;
     if(A.size()<=32)return true;
    }
    if(A.size()>34||!seen.insert(catalog_hash(A)).second||scouts>=nsearch)return false;
    ++scouts;const auto initial=A;
    for(int j=0;j<2000;j++){
      if(j%256==255)A=initial;if(!moves(A,Opt))break;flip(A,Opt[rng()%Opt.size()],rng()&1);
      if(A.size()<=33){
       if(emit.insert(catalog_hash(A)).second){
         cout<<(A.size()<=32?"SUCCESS ":"NEUTRAL ")<<k<<" "<<u<<" "<<v<<" "<<raw<<" "<<A.size()<<endl;
         for(auto t:A)cout<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";++neutral;
         if(A.size()<=32)return true;
       }
       if(A.size()<initial.size())break;
      }
    }
    return false;
  };
  for(int ri=0;ri<int(R.P.size());ri++)for(int lg=0;lg<int(L.P.size());lg++){
    B joint=0;for(int t=0;t<r;t++){
       __uint128_t i0=R.K[ri].image[t];if(i0&&(i0&~L.masks[lg])==0)joint|=B(1)<<t;
    }
    B b=L.deadout[lg]|R.K[ri].inbound|joint;
    int maxR=__builtin_popcountll(R.deadout[R.GforK[ri][0]]);
    for(int li:L.KforG[lg]){
      int n=__builtin_popcountll(b),e=__builtin_popcountll(L.K[li].inbound);
      if(n+e+maxR<r-target_raw)break;
      B x=b|L.K[li].inbound;int h=__builtin_popcountll(x);
      for(int rg:R.GforK[ri]){
        B y=R.deadout[rg];
        if(h+__builtin_popcountll(y)<r-target_raw)break;
        B dead=x|y;int n=r-__builtin_popcountll(dead);++tests;
        if(n>target_raw)continue;
        ++cand;auto A=project2(s,L,R,li,lg,ri,rg,dead);assert(int(A.size())==n);
        if(emit_terms(A,int(li*L.P.size()+lg),int(ri*R.P.size()+rg),n))return 0;
      }
    }
  }
  cout<<"source "<<k<<" axes "<<hL<<"/"<<hR<<" q "<<qL<<"/"<<qR<<" candidate_flag_tests "<<tests<<" feasible_flags "<<cand<<" best_after_tidy "<<best<<" flip_seeds "<<scouts<<" neutral "<<neutral<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
}
