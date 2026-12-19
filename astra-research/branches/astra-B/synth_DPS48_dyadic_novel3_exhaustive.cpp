#define DPS2_EMBEDDED
#include "synth_DPS48_dyadic_novel2_exhaustive.cpp"
int main(int argc,char**argv){
 bool unrestricted=argc>1;
 array<Mode,3>M;
 for(auto&u:M){
   int r,k;cin>>u.n>>r>>k;assert(k>=16);u.old.resize(k);u.arc.resize(r);
   for(int&i:u.old)cin>>i;for(auto&a:u.arc)cin>>a.v>>a.p>>a.q;
   for(auto&a:u.target)for(int&i:a)cin>>i;
 }
 array<array<int,48>,3> core{};
 for(int u=0;u<3;++u){
    vector<char>B(M[u].n,0);for(int i:M[u].old)B[i]=1;
    Reach C(M[u],B);C.run();for(int i=0;i<48;++i)for(int k=0;k<3;++k)if(C.ready[M[u].target[i][k]])core[u][i]|=1<<k;
 }
 for(int u=0;u<3;++u){
   array<int,48> allowed{};
   for(int k=0;k<48;++k)for(int i=0;i<3;++i)for(int j=0;j<3;++j)if((core[(u+1)%3][k]>>i&1)&&(core[(u+2)%3][k]>>j&1)){
     int h=3-i-j;if(0<=h&&h<=2)allowed[k]|=1<<h;
   }
   if(unrestricted)allowed.fill(7);
   const Mode&P=M[u];vector<char>B(P.n,0);for(int i:P.old)B[i]=1;
   vector<int> opt,novel;
   for(int j=16;j<P.n;++j)(B[j]?opt:novel).push_back(j);
   uint64_t pairs=0,singles=0,doubles=0,triples=0,quads=0;array<uint64_t,128> histogram{};
   for(unsigned iz=0;iz<(unrestricted?1:novel.size());++iz)for(unsigned iy=0;iy<(unrestricted?novel.size():iz);++iy)for(unsigned ix=0;ix<iy;++ix){
     ++pairs;int x=novel[ix],y=novel[iy],z=unrestricted?-1:novel[iz];
     B[x]=B[y]=1;if(z>=0)B[z]=1;
     Reach C(P,B);B[x]=B[y]=0;if(z>=0)B[z]=0;
     vector<int> E;
     for(int d:opt){++singles;C.run(d);if(C.goals(allowed))E.push_back(d);}
     assert(E.size()<histogram.size());++histogram[E.size()];
     if(E.size()<unsigned(unrestricted?3:4))continue;
     for(unsigned i=0;i<E.size();++i)for(unsigned j=0;j<i;++j){
       ++doubles;C.run(E[i],E[j]);if(!C.goals(allowed))continue;
       for(unsigned k=0;k<j;++k){
         ++triples;C.run(E[i],E[j],E[k]);if(!C.goals(allowed))continue;
         if(unrestricted){
           cout<<"SOL "<<u<<" "<<x<<" "<<y<<" "<<z<<" "<<E[i]<<" "<<E[j]<<" "<<E[k]<<"\n";return 0;
         }
         for(unsigned h=0;h<k;++h){
           // Reach's three omitted-value inputs, plus an explicit temporary cut on the fourth.
           vector<char> U=C.use;U[E[h]]=0;Reach F(P,U);++quads;F.run(E[i],E[j],E[k]);
           if(F.goals(allowed)){
              cout<<"SOL "<<u<<" "<<x<<" "<<y<<" "<<z<<" "<<E[i]<<" "<<E[j]<<" "<<E[k]<<" "<<E[h]<<"\n";return 0;
           }
         }
       }
     }
   }
   cout<<"MODE "<<u<<" "<<pairs<<" "<<singles<<" "<<doubles<<" "<<triples<<" "<<quads<<" HIST";
   for(unsigned i=0;i<histogram.size();++i)if(histogram[i])cout<<" "<<i<<":"<<histogram[i];
   cout<<endl;
 }
 cout<<"NONE\n";
}
