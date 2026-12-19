#define main d113_internal_main
#include "binary425_D113_full_replacement_screen.cpp"
#undef main
#include <chrono>
using G=Vec<1254>;
struct PairRow {V v;G g;};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<vector<Term>>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==33);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=uint32_t(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]);uint64_t total=0;auto t0=chrono::steady_clock::now();
 V target;for(int i=0;i<4;i++)for(int j=0;j<2;j++)for(int k=0;k<5;k++)target.set(((i*2+j)*10+j*5+k)*20+k*4+i);
 for(int i=lo;i<min(n,hi);i++){
  const auto&A=S[i];
  V q;for(auto t:A)q.add(te(t));assert((q^target).hi()<0);
  array<int,1600>L;L.fill(-1);vector<PairRow>P;P.reserve(1254);
  vector<G>K;
  for(int r=0;r<33;r++){
    int u=r*38;
    for(int h=0;h<3;h++)for(int k=0;k<D[h];k++,u++){
     Term t=A[r];t[h]=uint32_t(1)<<k;
     V v=te(t);G mask;mask.set(u);
     for(int s;(s=v.hi())>=0;){
       int j=L[s];if(j<0){L[s]=P.size();P.push_back({v,mask});break;}
       v.add(P[j].v);mask.add(P[j].g);
     }
     if(v.hi()<0)K.push_back(mask);
    }
  }
  assert(P.size()+K.size()==1254);
  for(unsigned r=0;r<33;r++){
    int base=r*38;array<uint64_t,38>B{};int p=(base&63);int w=base>>6;
    auto t=A[r];int p1=__builtin_ctz(t[1])+8,p2=__builtin_ctz(t[2])+18;
    uint64_t g1=t[0]^(uint64_t(t[1])<<8),g2=t[0]^(uint64_t(t[2])<<18);
    for(const G&v:K){
      uint64_t u=v.a[w]>>p;if(p+38>64)u|=v.a[w+1]<<(64-p);u&=(1ull<<38)-1;
      if((u>>p1)&1)u^=g1;if((u>>p2)&1)u^=g2;
      while(u){int x=63-__builtin_clzll(u);if(!B[x]){B[x]=u;break;}u^=B[x];}
    }
    uint64_t u=t[0];
    while(u){int x=63-__builtin_clzll(u);if(!B[x])break;u^=B[x];}
    if(!u){++total;cout<<"FEASIBLE "<<i<<" "<<r<<" tangent_nullity "<<K.size()<<endl;}
  }
  if(i%100==99)cout<<"progress "<<i<<" relaxed_candidates "<<total<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"DONE relaxed_candidates "<<total<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
