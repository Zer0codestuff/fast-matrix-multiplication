#include <array>
#include <vector>
#include <cassert>
#include <iostream>
#include <cstdint>
using namespace std;
using U=uint64_t;
struct Term{int i;array<U,3>x;};
int main(){
 int n,q;
 cin>>n>>q;assert(q==3||q==4);
 vector<Term>V(n);
 for(Term &z:V)cin>>z.i>>z.x[0]>>z.x[1]>>z.x[2];
 uint64_t checked=0,stops=0;
 auto decide=[&](array<int,4>I){
  ++checked;
  // A nonzero binary dependence in one axis marks every slot occurring
  // with coefficient one. Every slot needs to be marked in >=2 axes.
  int a=0,b=0;
  for(int h=0;h<3;h++){
   U w=0;unsigned hit=0;
   for(int g=1;g<(1<<q);g++){
    int j=__builtin_ctz(g);w^=V[I[j]].x[h];
    if(!w)hit|=g^(g>>1);
   }
   b|=a&hit;a|=hit;
   if(h==1&&a!=((1<<q)-1))return;
  }
  if(b!=((1<<q)-1))return;
  ++stops;for(int j=0;j<q;j++)cout<<V[I[j]].i<<(j+1==q?'\n':' ');
 };
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
  if(q==3)decide({i,j,k,0});
  else for(int l=k+1;l<n;l++)decide({i,j,k,l});
 }
 cerr<<"checked "<<checked<<" stops "<<stops<<'\n';
}
