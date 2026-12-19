#define D169_LIBRARY
#include "binary425_D169_output_full_tight_affine_replay.cpp"
#include "binary425_D216_physical_slice_support.hpp"
#include <fstream>
struct Cut0{U q,m;int g;};
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 vector<uint8_t>D0(1<<20);vector<PairSupport>C(1<<20);for(U q=1;q<(1<<20);q++){D0[q]=2*rk(q);C[q]=support(q);}
 ifstream f(argv[1]);string l;int cur=-1,all=0,passed=0,fail=0,phys=0;vector<Cut0>Z;
 while(getline(f,l))if(l.starts_with("CANDIDATE ")){
   istringstream I(l);string q;int seed,i,j,dim;U a,b;I>>q>>seed>>i>>j>>a>>b>>dim;if(!I)continue;
   if(cur!=seed){
      cur=seed;Z.clear();
      array<U,20>P{};for(int j=0;j<32;j++)for(U s=S[cur][j][2];s;s&=s-1)P[low(s)]|=1u<<j;
      U x=0,q=0;
      for(int a=1;a<1<<20;a++){int j=low(a);x^=P[j];q^=1u<<j;int g=wt(x)-D0[q];if(g<=2)Z.push_back({q,x,g});}
      sort(Z.begin(),Z.end(),[&](auto a,auto b){return D0[a.q]<D0[b.q];});
   }
   ++all;U f=~((1u<<i)|(1u<<j));
   array<PairSupport,32>K;for(auto&r:K)r={(1u<<16)-1,~U(0)};
   bool good=true;
   for(auto [q,m,g]:Z){
      U z=(m&f)|(U(__builtin_parity(q&a))<<i)|(U(__builtin_parity(q&b))<<j);
      assert(wt(z)>=D0[q]);
      if(wt(z)==D0[q]&&!intersect(q,z,C,K)){good=false;break;}
   }
   if(!good)++fail;
   else{++passed;cout<<"SURVIVES "<<seed<<' '<<i<<' '<<j<<' '<<a<<' '<<b<<'\n';}
   if(all%2000==0)cout<<"progress "<<all<<" tight_fail "<<fail<<" passed "<<passed<<endl;
 }
 cout<<"SUMMARY "<<all<<" tight_fail "<<fail<<" passed "<<passed<<endl;
}
