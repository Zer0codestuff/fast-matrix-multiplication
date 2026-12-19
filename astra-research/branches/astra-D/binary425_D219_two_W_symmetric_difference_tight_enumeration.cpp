#define D170_LIBRARY
#include "binary425_D170_output_single_replacement_exact_counts.cpp"
#include "binary425_D171_tight_physical_subformat_confinement.hpp"
#include "binary425_D216_physical_slice_support.hpp"
struct Cond {U q,act;int g;};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),dim=stoi(argv[3]),emit=stoi(argv[4]);
 vector<uint8_t> rank(1<<20);vector<PairSupport> Supp(1<<20);for(U q=1;q<(1<<20);q++){rank[q]=2*rk(q);Supp[q]=support(q);}
 PhysTest filter;uint64_t rej=0,numerated=0,passed=0,physical=0,def=0,pairs=0,generated=0,tight_fail=0;
 for(int k=lo;k<min(n,hi);k++){
  const auto&A=S[k];array<U,20>P{};
  for(int j=0;j<32;j++)for(U s=A[j][2];s;s&=s-1)P[low(s)]|=U(1)<<j;
  U x=0,q=0;vector<Cond>C,CT;bool impossible=false;
  for(int a=1;a<(1<<20);a++){
    int j=low(a);x^=P[j];q^=U(1)<<j;
    int g=wt(x)-rank[q];if(g< -2){impossible=true;break;}
    if(g<=1)C.push_back({q,x,g});if(g<=2)CT.push_back({q,x,g});
  }
  if(impossible){rej+=496;continue;}
  uint64_t count=0;sort(CT.begin(),CT.end(),[&](auto a,auto b){return rank[a.q]<rank[b.q];});
  for(int i=0;i<32;i++)for(int j=i+1;j<32;j++){
    U e=(1u<<i)|(1u<<j);bool ok=true;Forms F;vector<U>Q;
    for(auto [q,x,g]:C){
      int t=wt(x&e)-g;
      if(t>2){ok=false;break;}
      if(t==2){if(!F.push(q,1)){ok=false;break;}}
      if(t==1)Q.push_back(q);
    }
    if(!ok){rej++;continue;}
    ++pairs;int d=20-F.r;
    if(d>dim){++def;continue;}
    ++numerated;
    U f=F.point(0);vector<U>L;for(int u=0;u<20;u++)if(!F.P[u])L.push_back(F.point(1u<<u)^f);
    set<U>Constraints;
    for(U q:Q){
      U z=0;for(int l=0;l<int(L.size());l++)z|=U(__builtin_parity(q&L[l]))<<l;
      if(!z){if(!__builtin_parity(q&f)){ok=false;break;}continue;}
      z|=U(__builtin_parity(q&f))<<d;Constraints.insert(z);
    }
    if(!ok)continue;
    vector<U> W(1u<<d,f);
    for(int u=1;u<(1<<d);u++)W[u]=W[u&(u-1)]^L[low(u)];
    for(U sum=0;sum<(1u<<d);sum++){
       Forms Q0;bool ok=true;
       for(U z:Constraints)if(!__builtin_parity(z&sum)){
          if(!Q0.push(z&((1u<<d)-1),1^(z>>d))){ok=false;break;}
       }
       if(!ok)continue;
       vector<U> base{Q0.point(0)};
       for(int a=0;a<d;a++)if(!Q0.P[a]){
          U p=Q0.point(1u<<a)^base[0];int n=base.size();
          for(int b=0;b<n;b++)base.push_back(base[b]^p);
       }
       for(U a:base){
          U u=W[a],v=W[a^sum];if(u>v||!u||!v||u==A[i][2]||u==A[j][2]||v==A[i][2]||v==A[j][2])continue;
          ++count;++generated;
          array<PairSupport,32>K;for(auto&r:K)r={(1u<<16)-1,~U(0)};
          bool good=true;
          for(auto [q,x,g]:CT){
             U z=(x&~e)|(U(__builtin_parity(q&u))<<i)|(U(__builtin_parity(q&v))<<j);
             assert(wt(z)>=rank[q]);
             if(wt(z)==rank[q]&&!intersect(q,z,Supp,K)){good=false;break;}
          }
          if(!good){++tight_fail;continue;}
          Alg S=A;S[i][2]=u;S[j][2]=v;
          array<U,32>PA,PB;int t=0,k0=0;array<U,4> cert;
          if(filter.reject(S,PA,PB,t,k0,cert)){++physical;continue;}
          ++passed;
          if(passed<=uint64_t(emit))cout<<"CANDIDATE "<<k<<' '<<i<<' '<<j<<' '<<u<<' '<<v<<' '<<d<<'\n';
       }
    }

  }
  cout<<"clock "<<k<<" moderate_dimension_output_pairs "<<count<<" physical_survivors_total "<<passed<<" deferred "<<def<<endl;
 }
 cout<<"SUMMARY scalar_pair_reject "<<rej<<" initial_affine_feasible_pairs "<<pairs<<" affine_enumerated "<<numerated<<" deferred "<<def<<" candidates "<<generated<<" tight_rejected "<<tight_fail<<" physical_rejected "<<physical<<" remain "<<passed<<endl;
}
