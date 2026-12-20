#define D384_LIBRARY
#include "binary425_D384_neutral_pairspan_quota2_three_exterior.cpp"
int pa(unsigned a){unsigned u=0,v=0;for(int j=0;j<4;j++)u|=((a>>(2*j))&1)<<j,v|=((a>>(2*j+1))&1)<<j;return u&&v&&u!=v?2:1;}
int pb(unsigned b){unsigned u=b&31,v=b>>5;return u&&v&&u!=v?2:1;}
int main(){
 int i,n,d;uint64_t tests=0,passed=0;array<uint64_t,3>hist{};
 while(cin>>i>>n>>d){
  R80 R;E A,B;
  for(int j=0;j<n;j++){unsigned a,b;assert(cin>>a>>b);assert(a&&b);A.ins(a);B.ins(b);R.insert(dy(a,b),1ull<<j);}assert(R.r==n);
  vector<unsigned>X{0},Y;for(U u:A.p)if(u){size_t k=X.size();for(size_t j=0;j<k;j++)X.push_back(X[j]^unsigned(u));}for(U u:B.p)if(u)Y.push_back(unsigned(u));
  array<vector<U>,3>C;
  for(unsigned a:X)if(a){
   array<V,80>P{};array<unsigned,80>Z{};vector<unsigned>N;vector<U>Q;
   for(int j=0;j<int(Y.size());j++){
    auto [x,q]=R.reduce(dy(a,Y[j]));Q.push_back(q);unsigned c=1u<<j;
    for(;x;){int k=lead(x);if(P[k])x^=P[k],c^=Z[k];else{P[k]=x;Z[k]=c;break;}}
    if(!x)N.push_back(c);
   }
   for(unsigned u=1;u<(1u<<N.size());u++){
    unsigned b=0;for(unsigned q=u;q;q&=q-1)b^=N[__builtin_ctz(q)];assert(b);U w=0;unsigned v=0;
    for(unsigned q=b;q;q&=q-1){w^=Q[__builtin_ctz(q)];v^=Y[__builtin_ctz(q)];}assert(w&&v);
    C[pa(a)+pb(v)-2].push_back(w);
   }
  }
  E S;int cost=0;
  for(int i=0;i<3;i++)for(U w:C[i]){int k=S.r;S.ins(w);if(S.r>k)cost+=i;}
  assert(S.r==n&&cost<=d);++tests;if(cost<d)++hist[0];else{++passed;cout<<"LOCAL_SURVIVES "<<i<<' '<<n<<' '<<d<<'\n';}
 }
 cout<<"SUMMARY "<<tests<<" lowered "<<hist[0]<<" unchanged "<<passed<<endl;
}
