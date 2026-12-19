#define D169_LIBRARY
#include "binary425_D169_output_full_tight_affine_replay.cpp"
#include "binary425_D171_tight_physical_subformat_confinement.hpp"
struct PairSupport { U A,B; };
PairSupport support(U q){
  auto X=R(q);U A=1,B0=1;
  for(int j=0;j<5;j++){
    U u=0;for(int i=0;i<4;i++)u|=((X[i]>>j)&1)<<i;
    U z=A;for(U s=A;s;s&=s-1)z|=1u<<(low(s)^u);A=z;
  }
  for(int i=0;i<4;i++){U u=X[i],z=B0;for(U s=B0;s;s&=s-1)z|=1u<<(low(s)^u);B0=z;}
  return {A,B0};
}
bool intersect(U q,U m,const vector<PairSupport>& C,array<PairSupport,32>& P){
    const auto c=C[q];
    for(U t=m;t;t&=t-1){int s=low(t);P[s].A&=c.A;P[s].B&=c.B;if(P[s].A==1||P[s].B==1)return false;}
    return true;
}
struct Dictionary {
 array<U,32>P{},R{};int r=0;
 void add(U u,U q) {
  while(u){int j=31-__builtin_clz(u);if(P[j]){u^=P[j];q^=R[j];}else{P[j]=u;R[j]=q;r++;return;}}
  assert(!q);
 }
 pair<U,U> reduction(U x)const{
   U q=0,r=0;
   while(x){int j=31-__builtin_clz(x);if(P[j]){x^=P[j];q^=R[j];}else{x^=U(1)<<j;r|=U(1)<<j;}}
   return {r,q};
 }
};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),emit=stoi(argv[3]);
 vector<uint8_t>rank(1<<20);vector<PairSupport>C(1<<20);for(U q=1;q<(1<<20);q++){rank[q]=rk(q);C[q]=support(q);}
 PhysTest filter;
 uint64_t full=0;map<int,int>states;auto start=chrono::steady_clock::now();
 for(int k=lo;k<min(n,hi);k++){
   const auto&A=S[k];array<U,20>P{};auto E0=standard(2,0,1);
   for(int j=0;j<32;j++)for(U s=A[j][2];s;s&=s-1){P[low(s)]|=U(1)<<j;E0[low(s)].add(dy(A[j][0],A[j][1],10));}
   U delta=0;V e;for(int f=0;f<20;f++)if(E0[f].hi()>=0){if(delta)assert(E0[f].a==e.a);else e=E0[f];delta|=U(1)<<f;}
   assert(delta);
   U forbidden=0;for(int j=0;j<32;j++)if(A[j][2]==delta)forbidden|=1u<<j;
   Dictionary H;int q0=low(delta);
   for(int j=0;j<20;j++)if(j!=q0){
     U q=1u<<j,v=P[j];if((delta>>j)&1){q^=1u<<q0;v^=P[q0];}H.add(v,q);
   }
   assert(H.r==19);
   // No full-rank W assumption is needed: the restriction q dot Delta=0 is injective.
   vector<int> free;for(int j=0;j<32;j++)if(!H.P[j])free.push_back(j);
   assert(free.size()==13);
   array<B,32>V0{};
   for(int j=0;j<32;j++){
      auto [r,p]=H.reduction(1u<<j);U t=0;for(int l=0;l<13;l++)t|=((r>>free[l])&1)<<l;
      V0[j]=B(t)+(B(p)<<13);
   }
   vector<U> X(1<<20);
   for(int j=0;j<20;j++)for(int k=0;k<(1<<j);k++)X[k+(1<<j)]=X[k]^P[j];
   array<PairSupport,32> universal;for(auto&r:universal)r={(1u<<16)-1,~U(0)};
   bool good=true;
   for(U q=1;q<(1<<20);q++)if(!__builtin_parity(q&delta)){
     const int w=wt(X[q]);if(w<2*rank[q]||(w==2*rank[q]&&!intersect(q,X[q],C,universal))){good=false;break;}
   }
   if(!good){cout<<"UNIVERSAL "<<k<<' '<<delta<<endl;states[0]++;continue;}
   vector<vector<U>>group(1<<13);
   auto append=[&](auto&&self,int s,int left,int cost,B p)->void{
      if(!left){group[p&8191].push_back(U(p>>13)+(U(cost)<<20));return;}
      if(32-s<left)return;
      for(int j=s;j<=32-left;j++)self(self,j+1,left-1,cost,p^V0[j]);
   };
   for(int z=0;z<=8;z++)append(append,0,z,z,0);
   array<vector<U>,5>L;int bad=0;
   for(U q=0;q<1<<20;q++){
     if(__builtin_parity(q&delta))L[rank[q]].push_back(q);
     else if(wt(X[q])<2*rank[q])++bad;
   }
   if(bad){cout<<"bad unchanged "<<k<<' '<<bad<<endl;continue;}
   for(int h=1;h<=4;h++)L[h].insert(L[h].end(),L[h-1].begin(),L[h-1].end());
   assert(L[4].size()==1<<19);
   vector<U>O;uint64_t tests=0,scalar_count=0,conf_count=0,physical_count=0;int empty=0,tiny=0;map<int,int> histogram;
   for(U s=0;s<8192;s++){
     auto &Q=group[s];if(!Q.size())empty++;
     int w=Q.size()?(Q[0]>>20)/2:4;
     if(!w){++tiny;continue;}
     U h=Q.size()?Q[0]&((1u<<20)-1):0,rem=0;
     for(int d=0;d<13;d++)if((s>>d)&1)rem|=1u<<free[d];
     vector<U>Z;for(int j=1;j<int(Q.size());j++)Z.push_back(Q[j]^h);
     for(U q:L[w]){
       U edit=rem^X[q^h];if(edit&forbidden)continue;
       ++tests;bool pass=true;
       for(U y:Z)if(2*rank[q^(y&((1u<<20)-1))]>(y>>20)){pass=false;break;}
       if(!pass)continue;
       ++scalar_count;
       auto Pwork=universal;
       for(U y:Q){
         U q2=q^h^(y&((1u<<20)-1));
         if(2*rank[q2]!=(y>>20))continue;
         if(!intersect(q2,X[q2]^edit,C,Pwork)){pass=false;break;}
       }
       if(!pass){++conf_count;continue;}
       Alg T=A;for(U z=edit;z;z&=z-1)T[low(z)][2]^=delta;
       array<U,32>PA,PB;int tight=0,kind=0;array<U,4> cert;
       if(filter.reject(T,PA,PB,tight,kind,cert)){++physical_count;continue;}
       for(int i=0;i<32;i++)if((Pwork[i].A&PA[i])==1||(Pwork[i].B&PB[i])==1){pass=false;break;}
       if(!pass){++physical_count;continue;}
       O.push_back(edit);histogram[wt(edit)]++;
     }
   }
   full+=O.size();states[O.size()]++;
   cout<<"clock "<<k<<" viable "<<O.size()<<" considered "<<tests<<" scalar "<<scalar_count<<" confinement_rejected "<<conf_count<<" physical_rejected "<<physical_count<<" empty_cosets "<<empty<<" no_low_rank_cosets "<<tiny<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
   for(auto [h,s]:histogram)cout<<"HIST "<<k<<' '<<h<<' '<<s<<'\n';
   if(int(O.size())<=emit)for(U p:O)cout<<"CANDIDATE "<<k<<' '<<delta<<' '<<p<<' '<<wt(p)<<'\n';
 }
 cout<<"SUMMARY "<<lo<<' '<<hi<<" full "<<full<<endl;
 for(auto [s,n]:states)cout<<s<<' '<<n<<endl;
}
