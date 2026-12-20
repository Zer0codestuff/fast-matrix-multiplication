#define main d639_main
#include "binary425_D639_single_dirty_palette_affine_capacity.cpp"
#undef main
int main(int argc,char**argv){
 const U n=5,a=stoi(argv[1]),b=stoi(argv[2]);
 auto A=letters(n,a,true),B=letters(n,b,false);
 uint64_t full=0,all=0,oneA=0,bothA=0,oneCorner=0,bothCorner=0;array<uint64_t,5>hist{};
 for(auto p:A)for(auto q:B){
  E P,F;for(U i=0;i<n;i++)P.ins(dy(p[i],q[i])),F.ins(dy(p[i],q[i]),1u<<i);
  if(P.r!=5)continue;++full;vector<array<U,3>>atom;
  for(U aa=1;aa<(1u<<a);aa++)for(U bb=1;bb<(1u<<b);bb++){
   auto[z,f]=F.solve(dy(aa,bb));if(!z)atom.push_back({aa,bb,f});
  }
  for(U f=1;f<(1u<<n);f++)for(U g=1;g<(1u<<n);g++)if(f!=g){
   E K;array<U,4>X{},Y{};
   for(auto[u,v,z]:atom){
    U r=__builtin_parity(f&z)|(__builtin_parity(g&z)<<1);
    if(!r)K.ins(z);else X[r]|=1u<<u,Y[r]|=1u<<v;
   }
   if(K.r!=3||!X[1]||!X[2])continue;++all;
   int A=0,C=0;
   for(U r:{1u,2u}){
    if(__builtin_popcount(X[r])>1)++A;
    bool ok=false;
    for(U u=X[r];u;u&=u-1)for(U v=Y[r];v;v&=v-1){
     auto [z,k]=P.solve(dy(__builtin_ctz(u),__builtin_ctz(v)));if(z)ok=true;
    }
    if(ok)++C;
   }
   if(A)++oneA;if(A==2)++bothA;if(C)++oneCorner;if(C==2)++bothCorner;
  }
 }
 cout<<"SUMMARY Awidth "<<a<<" Bwidth "<<b<<" full "<<full<<" labels "<<all<<" oneA "<<oneA<<" bothA "<<bothA<<" oneCorner "<<oneCorner<<" bothCorner "<<bothCorner<<endl;
}
