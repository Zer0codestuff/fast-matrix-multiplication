#define D376_LIBRARY
#include "binary425_D376_w8_B3_weight4_projected_occupancy.cpp"
using Three=array<array<U,3>,3>;
bool test(const Three&H,U a){
 E Q;
 for(U i=0;i<3;i++)Q.ins(pm(1u<<i,1u<<i,3));
 if(!Q.ins(pm(a,2,3))||!Q.ins(pm(a^1,3,3)))return false;
 if(!Q.ins(pm(a^1,1,3)))return false;
 for(U i=0;i<3;i++)for(U q=0;q<3;q++)if(H[i][q])if(!Q.ins(pm(H[i][q],1u<<i,3)))return false;
 return Q.r==12;
}
int main(int argc,char**argv){
 vector<U>V;vector<Sub>A;for(U a=1;a<16;a++)for(U q=1;q<=3;q++)V.push_back(pm(a,q,2));
 gen(A,V,4);assert(A.size()==18503);
 array<array<U,65536>,3>shift{};
 for(U i=0;i<3;i++)for(U x=1;x<65536;x++)shift[i][x]=shift[i][x&(x-1)]^(1u<<(__builtin_ctz(x)^(1u<<i)));
 int lo=argc>1?stoi(argv[1]):0,hi=argc>2?stoi(argv[2]):18503;
 uint64_t raw=0,match=0,space=0,rank=0;
 for(int i=lo;i<int(A.size())&&i<hi;i++){
  const auto&X=A[i];
  for(int j=0;j<int(A.size());j++){
   const auto&Y=A[j];
   Three H{};bool ok=true;
   for(int a=0;a<3;a++){
    U n=0;for(U q=0;q<3;q++){H[a][q]=X.P[q]&shift[a][Y.P[q]];n+=(H[a][q]!=0);}
    if(n!=2){ok=false;break;}
   }
   if(!ok)continue;++raw;
   if(X.meet(Y))continue;++match;
   for(int a=0;a<3;a++)for(int q=0;q<3;q++)if(H[a][q]){assert(!(H[a][q]&(H[a][q]-1)));H[a][q]=__builtin_ctz(H[a][q]);}
   bool yes=false;
   for(U a:{3u,4u,5u,6u,7u,8u}){
    ++space;if(!test(H,a))continue;++rank;yes=true;
    cout<<"PASS "<<i<<' '<<j<<" A2 "<<a<<" pairs";
    for(auto g:H)for(U x:g)cout<<' '<<x;cout<<'\n';
   }
  }
  if(i%128==127)cout<<"progress "<<i+1<<" raw "<<raw<<" match "<<match<<" kernels "<<space<<" rank7 "<<rank<<endl;
 }
 cout<<"SUMMARY range "<<lo<<' '<<hi<<" raw "<<raw<<" match "<<match<<" kernels "<<space<<" rank7 "<<rank<<endl;
}
