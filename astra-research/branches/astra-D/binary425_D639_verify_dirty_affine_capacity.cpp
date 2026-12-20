#define main d639_main
#include "binary425_D639_single_dirty_palette_affine_capacity.cpp"
#undef main
int main(int argc,char**argv){
 const U n=stoi(argv[1]),a=stoi(argv[2]),b=stoi(argv[3]);
 assert(b+1==n);
 auto A=letters(n,a,false);uint64_t full=0,sign=0,yes=0;
 array<array<uint64_t,5>,5>hist{};
 for(U r=1;r<=b;r++)for(auto x:A){
  T y{};for(U i=0;i<b;i++)y[i]=1u<<i;y[b]=(1u<<r)-1;
  E P;array<U,32>V{};vector<array<U,3>>atom;
  for(U i=0;i<n;i++)P.ins(dy(x[i],y[i]));if(P.r!=int(n))continue;++full;
  // Independently enumerate all physical rank-one rays and solve their
  // literal coordinates in the chosen full physical basis.
  E F;for(U i=0;i<n;i++)F.ins(dy(x[i],y[i]),1u<<i);
  for(U a0=1;a0<(1u<<a);a0++)for(U b0=1;b0<(1u<<b);b0++){
   auto[z,f]=F.solve(dy(a0,b0));if(!z)atom.push_back({a0,b0,f});
  }
  for(U f=1;f<(1u<<n);f++){
   E Z,X,Y;
   for(auto [a0,b0,c]:atom)if(!__builtin_parity(f&c))Z.ins(c);else X.ins(a0|16),Y.ins(b0|16);
   if(Z.r!=int(n-1))continue;++sign;assert(X.r&&Y.r);
   ++hist[X.r-1][Y.r-1];if(X.r>=4&&Y.r>=4)++yes;
  }
 }
 cout<<"SUMMARY "<<n<<' '<<a<<' '<<b<<" A_ordered "<<A.size()<<" B_relation_reps "<<b<<" full "<<full<<" signs "<<sign<<" pass "<<yes<<endl;
 for(U i=0;i<5;i++)for(U j=0;j<5;j++)if(hist[i][j])cout<<"HIST "<<i<<' '<<j<<' '<<hist[i][j]<<endl;
}
