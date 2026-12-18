#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <tuple>
#include <vector>
#include <climits>
using namespace std;
using u=unsigned __int128;
int aDim=8,bDim=8,cDim=8;
struct Term{int a,b,c;};
struct State{ vector<u>S; vector<int>D;};
struct Choice{
 vector<Term> Terms;State next;int score=INT_MAX;
};
mt19937 rng(17021423);
int rankM(u x){
 int basis[16]={},r=0;
 for(int i=0;i<aDim;i++){
  int z=(x>>(bDim*i))&((1<<bDim)-1);
  while(z){int k=31-__builtin_clz(z);if(basis[k])z^=basis[k];else{basis[k]=z;++r;break;}}
 }
 return r;
}
bool addb(int *bas,int v){
 while(v){int k=31-__builtin_clz(v);if(bas[k])v^=bas[k];else{bas[k]=v;return true;}}
 return false;
}
u ab(int a,int b){
 u z=0;for(int i=0;i<aDim;i++)if(a>>i&1)z|=u(b)<<(bDim*i);return z;
}
vector<u> expansion(const vector<u>&A){
 vector<u>Q(1<<A.size(),0);
 for(unsigned i=1;i<Q.size();i++){int k=__builtin_ctz(i);Q[i]=Q[i^(1<<k)]^A[k];}
 return Q;
}
vector<pair<int,int>> decomp(u M,bool randomize){
 int basis[16]={};vector<int>A,B;
 for(int j=0;j<bDim;j++){
  int x=0;for(int i=0;i<aDim;i++)x|=((M>>(bDim*i+j))&1)<<i;
  if(addb(basis,x))A.push_back(x);
 }
 int r=A.size();B.resize(r);
 if(randomize && r>=2){
  for(int j=0;j<3*r;j++){int k=rng()%r,l=rng()%r;if(k!=l)A[k]^=A[l];}
 }
 vector<int>G(1<<r), map(1<<aDim,-1);
 map[0]=0;
 for(int x=1;x<(1<<r);x++){int i=__builtin_ctz(x);G[x]=G[x^(1<<i)]^A[i];map[G[x]]=x;}
 for(int j=0;j<bDim;j++){
  int x=0;for(int i=0;i<aDim;i++)x|=((M>>(bDim*i+j))&1)<<i;
  int q=map[x];assert(q>=0);
  for(int i=0;i<r;i++)if(q>>i&1)B[i]|=1<<j;
 }
 vector<pair<int,int>>N;
 u check=0;
 for(int i=0;i<r;i++){N.emplace_back(A[i],B[i]);check^=ab(A[i],B[i]);}
 assert(check==M);return N;
}
Choice step(const State& st,int branches,bool seedG){
 int d=st.S.size();auto Q=expansion(st.S);
 vector<pair<int,int>>masks;
 for(int i=1;i<(1<<d);i++)masks.emplace_back(rankM(Q[i]),i);
 stable_sort(masks.begin(),masks.end());
 Choice best;
 for(int k=0;k<branches;k++){
  int sample=(k==0 || seedG)?0:rng()%min<int>(masks.size(),1+max(2,d*d/2));
  int f=masks[sample].second, fp=__builtin_ctz(f);
  auto S=decomp(Q[f],!seedG || k>0);
  vector<u>VV;for(auto [a,b]:S)VV.push_back(ab(a,b));
  auto P=expansion(VV);
  vector<tuple<int,int,int>> candidates;
  for(int w=1;w<(1<<d);w++)if(!(w>>fp&1)){
   int q0=0,br=rankM(Q[w]);
   for(unsigned q=1;q<P.size();q++){
    int nr=rankM(P[q]^Q[w]);
    if(nr<br || (nr==br && (!seedG && (rng()&7)==0))){br=nr;q0=q;}
   }
   candidates.emplace_back(br,w,q0);
  }
  if(!seedG)shuffle(candidates.begin(),candidates.end(),rng);
  stable_sort(candidates.begin(),candidates.end(),[](auto a,auto b){return get<0>(a)<get<0>(b);});
  vector<int>forms{f},adjust{0};
  int bas[16]={};addb(bas,f);int score=S.size();
  for(auto [r,w,q]:candidates)if(addb(bas,w)){
   forms.push_back(w);adjust.push_back(q);score+=r;
  }
  assert((int)forms.size()==d);
  if(score<best.score || (score==best.score && !seedG && (rng()&3)==0)){
   best=Choice{};best.score=score;
   vector<int>D(d,-1);
   for(int z=0;z<(1<<d);z++){
    int w=0;for(int i=0;i<d;i++)w|=(__builtin_parity(unsigned(z&forms[i]))<<i);
    if(w && !(w&(w-1))){
      int a=0;for(int j=0;j<d;j++)if(z>>j&1)a^=st.D[j];
      D[__builtin_ctz(unsigned(w))]=a;
    }
   }
   for(int i=0;i<(int)S.size();i++){
    int a=D[0];for(int j=1;j<d;j++)if(adjust[j]>>i&1)a^=D[j];
    best.Terms.push_back({S[i].first,S[i].second,a});
   }
   for(int j=1;j<d;j++){
    u m=Q[forms[j]]^P[adjust[j]];
    if(m){best.next.S.push_back(m);best.next.D.push_back(D[j]);}
   }
  }
 }
 return best;
}
vector<Term> run(const State&S,int branches,bool seedG){
 if(S.S.empty())return {};
 auto C=step(S,branches,seedG);auto R=run(C.next,branches,seedG);
 R.insert(R.end(),C.Terms.begin(),C.Terms.end());return R;
}
void verify(const State&S,const vector<Term>&R){
 vector<u>original(cDim),sum(cDim);
 for(unsigned i=0;i<S.S.size();i++)for(int k=0;k<cDim;k++)if(S.D[i]>>k&1)original[k]^=S.S[i];
 for(auto [a,b,c]:R)for(int k=0;k<cDim;k++)if(c>>k&1)sum[k]^=ab(a,b);
 assert(sum==original);
}
int main(int argc,char**argv){
 int loops=argc>1?stoi(argv[1]):1000, branches=argc>2?stoi(argv[2]):20;
 if(argc>3)rng.seed(stoi(argv[3]));
 State S;
 cin>>aDim>>bDim>>cDim;assert(aDim*bDim<=128 && aDim<16 && bDim<16 && cDim<16);
 for(int i=0;i<cDim;i++){u x=0;string y;cin>>y;for(char c:y)x=x*10+(c-'0');S.S.push_back(x);S.D.push_back(1<<i);}
 int best=INT_MAX,keep=argc>4?stoi(argv[4]):0;
 for(int i=0;i<loops;i++){
  auto X=run(S,branches,i==0);
  if((int)X.size()<best || (int)X.size()<=keep){
   verify(S,X);best=min<int>(best,X.size());cout<<"verified greedy rank "<<X.size()<<" iteration "<<i<<" terms";
   for(auto [a,b,c]:X)cout<<" "<<a<<","<<b<<","<<c;
   cout<<"\n";cout.flush();
  }
 }
}
