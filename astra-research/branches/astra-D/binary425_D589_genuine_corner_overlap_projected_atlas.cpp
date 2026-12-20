#define D376_LIBRARY
#include "binary425_D376_w8_B3_weight4_projected_occupancy.cpp"
#include <map>
using W=uint64_t;
using Mk=array<array<U,3>,3>;
struct Bshape{U a;E S;array<E,3>D;Bshape(U a):a(a){for(U i=0;i<3;i++)S.ins(pm(1u<<i,1u<<i,3));assert(S.ins(pm(a,2,3)));}};
bool test(const Mk&H,const Bshape&F){
 E A=F.S;
 for(U i=0;i<3;i++){
  E K=F.S;for(U q=0;q<3;q++)for(U s=H[i][q];s;s&=s-1){U a=__builtin_ctz(s);U v=pm(a,1u<<i,3);A.ins(v);K.ins(v);}
  U r=K.r-F.S.r;
  if((i==0&&r<3)||(i==1&&!r)||(i==2&&r<2))return false;
 }
 return A.r>=11;
}
struct Key{array<uint64_t,4>S{};bool operator<(const Key&o)const{return S<o.S;}};
vector<array<U,6>>iso(const vector<Sub>&A){
 array<U,3>g{1,2,3};vector<array<U,3>>G;do{G.push_back(g);}while(next_permutation(g.begin(),g.end()));
 vector<array<U,6>>T(A.size());map<Key,U>Ind;for(U i=0;i<A.size();i++)Ind.emplace(Key{A[i].M},i);
 auto apply=[](U x,const array<U,3>&g){U y=0;for(U j=0;j<4;j++){U q=(x>>(2*j))&3;if(q)y|=g[q-1]<<(2*j);}return y;};
 for(U i=0;i<A.size();i++)for(U h=0;h<6;h++){
  Key P;auto&F=A[i];for(U j=0;j<4;j++)for(uint64_t row=F.M[j];row;row&=row-1){U u=apply(j*64+__builtin_ctzll(row),G[h]);P.S[u>>6]|=1ull<<(u&63);}
  T[i][h]=Ind.at(P);
 }
 return T;
}
int main(int argc,char**argv){
 vector<U>V;vector<Sub>A,B;for(U a=1;a<16;a++)for(U q=1;q<=3;q++)V.push_back(pm(a,q,2));
 gen(A,V,5);gen(B,V,4);assert(A.size()==23670&&B.size()==18503);
 auto alpha=iso(A),beta=iso(B);
 array<array<U,65536>,3>shift{};
 for(U i=0;i<3;i++)for(U x=1;x<65536;x++)shift[i][x]=shift[i][x&(x-1)]^(1u<<(__builtin_ctz(x)^(1u<<i)));
 vector<Bshape>F;for(U a:{1u,3u,4u,5u,6u,7u,8u})F.emplace_back(a);
 int mode=argc>1?stoi(argv[1]):3,lo=argc>2?stoi(argv[2]):0,hi=argc>3?stoi(argv[3]):23670;
 uint64_t raw=0,match=0,canon=0,sign=0,rank=0;
 for(int i=lo;i<int(A.size())&&i<hi;i++){
  const auto&X=A[i];U xa=X.P[0]|X.P[1]|X.P[2];if(!(xa>>2&1))continue;
  for(int j=0;j<int(B.size());j++){
   const auto&Y=B[j];U ya=Y.P[0]|Y.P[1]|Y.P[2];
   Mk H{};bool good=true;
   for(int a=0;a<3;a++){
    U n=0;for(U q=0;q<3;q++){H[a][q]=X.P[q]&shift[a][Y.P[q]];n+=__builtin_popcount(H[a][q]);}
    if(n<(a==0?3:a==1?1:2)){good=false;break;}
   }
   if(!good)continue;++raw;
   if(X.meet(Y)!=mode)continue;++match;
   for(U g=0;g<6;g++)if(pair<U,U>{alpha[i][g],beta[j][g]}<pair<U,U>{i,j}){good=false;break;}
   if(!good)continue;++canon;
   for(const auto&f:F){
    if(!(xa&(ya|(1u<<f.a))))continue;++sign;
    if(!test(H,f))continue;++rank;
    cout<<"PASS "<<i<<' '<<j<<" G "<<f.a<<" projected";
    for(auto g:H)for(U x:g)cout<<' '<<x;cout<<'\n';
   }
  }
  if(i%128==127)cout<<"progress "<<i+1<<" raw "<<raw<<" match "<<match<<" canon "<<canon<<" anchors "<<sign<<" rank7 "<<rank<<endl;
 }
 cout<<"SUMMARY mode "<<mode<<" range "<<lo<<' '<<hi<<" raw "<<raw<<" match "<<match<<" canon "<<canon<<" anchors "<<sign<<" rank7 "<<rank<<endl;
}
