#define main run_novel_one_inc
#include "synth_DPS48_dyadic_novel1_exhaustive.cpp"
#undef main
struct Reach {
 const Mode&m;vector<Arc>a;vector<vector<int>> inc;
 vector<char> use,ready,need;vector<int> queue;
 Reach(const Mode&m0,vector<char>use0):m(m0),inc(m.n),use(use0),ready(m.n),queue(m.n) {
   for(const auto&A:m.arc)if(use[A.v]&&use[A.p]&&use[A.q]){
     int s=a.size();a.push_back(A);inc[A.p].push_back(s);if(A.p!=A.q)inc[A.q].push_back(s);
   }
   need.resize(a.size());
 }
 void run(int x=-1,int y=-1,int z=-1){
   fill(ready.begin(),ready.end(),0);
   for(unsigned i=0;i<a.size();++i)need[i]=a[i].p==a[i].q?1:2;
   int k=0,h=16;for(int i=0;i<h;++i){queue[i]=i;ready[i]=1;}
   while(k<h)for(int j:inc[queue[k++]])if(!(--need[j])){
      int v=a[j].v;if(v==x||v==y||v==z||ready[v])continue;ready[v]=1;queue[h++]=v;
   }
 }
 bool goals(const array<int,48>&allowed)const {
   for(int i=0;i<48;++i){
     int ok=0;for(int j=0;j<3;++j)if(ready[m.target[i][j]])ok|=1<<j;
     if(!(ok&allowed[i]))return false;
   }
   return true;
 }
};
#ifndef DPS2_EMBEDDED
int main(){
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
   const Mode&P=M[u];vector<char>B(P.n,0);for(int i:P.old)B[i]=1;
   vector<int> opt,novel;
   for(int j=16;j<P.n;++j)(B[j]?opt:novel).push_back(j);
   uint64_t pairs=0,singles=0,doubles=0,triples=0;array<uint64_t,128> histogram{};
   for(unsigned iy=0;iy<novel.size();++iy)for(unsigned ix=0;ix<iy;++ix){
     ++pairs;int x=novel[ix],y=novel[iy];
     B[x]=B[y]=1;Reach C(P,B);B[x]=B[y]=0;
     vector<int> E;
     for(int z:opt){++singles;C.run(z);if(C.goals(allowed))E.push_back(z);}
     assert(E.size()<histogram.size());++histogram[E.size()];
     for(unsigned i=0;i<E.size();++i)for(unsigned j=0;j<i;++j){
       ++doubles;C.run(E[i],E[j]);if(!C.goals(allowed))continue;
       for(unsigned k=0;k<j;++k){
         ++triples;C.run(E[i],E[j],E[k]);
         if(C.goals(allowed)){
           cout<<"SOL "<<u<<" "<<x<<" "<<y<<" "<<E[i]<<" "<<E[j]<<" "<<E[k]<<"\n";
           return 0;
         }
       }
     }
   }
   cout<<"MODE "<<u<<" "<<pairs<<" "<<singles<<" "<<doubles<<" "<<triples<<" HIST";
   for(unsigned i=0;i<histogram.size();++i)if(histogram[i])cout<<" "<<i<<":"<<histogram[i];
   cout<<"\n";
 }
 cout<<"NONE\n";
}

#endif
