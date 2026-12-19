#define D169_LIBRARY
#include "binary425_D169_output_full_tight_affine_replay.cpp"
#include "binary425_D171_tight_physical_subformat_confinement.hpp"
int main(int argc,char **argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]);
 bool replacements=argc>=4;
 vector<array<U,3>> J;
 if(replacements){
  istream *F=&cin;std::string t;
  // initial tensor input is followed by candidate triples if invoked in compound mode
  *F>>t;assert(t=="CANDIDATES");int m;*F>>m;
  for(int j=0;j<m;j++){array<U,3>K;*F>>K[0]>>K[1]>>K[2];J.push_back(K);}
  assert(*F);
 } else for(U j=0;j<U(n);j++)J.push_back({j,32,0});
 PhysTest test;array<U,3>C{};
 for(int l=lo;l<min(hi,int(J.size()));l++){
   auto [j,s,w]=J[l];auto A=S[j];if(s<32)A[s][2]=w;
   array<U,32>PA,PB;int t=0,k=0;array<U,4> cert;
   bool reject=test.reject(A,PA,PB,t,k,cert);assert(reject==(k!=0));C[k]++;
   if(k)cout<<"reject "<<l<<' '<<j<<' '<<s<<' '<<w<<" kind "<<k<<" certificate "<<cert[0]<<' '<<cert[1]<<' '<<cert[2]<<' '<<cert[3]<<'\n';
   else cout<<"survives "<<l<<' '<<j<<' '<<s<<' '<<w<<" tight "<<t<<'\n';
   if(l%200==199)cout<<flush;
 }
 cout<<"SUMMARY survives "<<C[0]<<" lower "<<C[1]<<" incompatible_tight "<<C[2]<<endl;
}
