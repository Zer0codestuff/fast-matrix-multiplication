#define main rank_local_unused_main
#include "tensor_local_subsets.cpp"
#undef main
#include <unordered_set>
using U=uint64_t;
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);int maxk=argc>1?atoi(argv[1]):5,N;cin>>N;assert(N<=64&&maxk<=6);
 vector<vector<V>> A(3,vector<V>(N));for(auto& Z:A)for(auto& x:Z)for(int&v:x)cin>>v;
 iv[1]=1;for(int a=2;a<P;a++)iv[a]=mod(-int64_t(P/a)*iv[P%a]);
 vector<int>ids;vector<unordered_set<U>> bad(3);int badcnt[3][7]={};
 auto krank=[&](U mask,int k,int t){
    int r=k;
    for(U q=mask;q;q=(q-1)&mask){int b=__builtin_popcountll(q);if(b<=r&&bad[t].count(q))r=b-1;}
    return r;
 };
 for(int k=2;k<=maxk;k++){
   long long ct=0,unsafe=0;map<array<int,3>,long long> pats;int minsum=100;
   function<void(int,U)> fn=[&](int i,U mask){
      if(ids.size()==k){
         array<int,3>r;
         for(int t=0;t<3;t++){
            r[t]=krank(mask,k,t);
            if(r[t]==k&&matrank(A[t],ids)<k){bad[t].insert(mask);badcnt[t][k]++;r[t]=k-1;}
         }
         int d=r[0]+r[1]+r[2];minsum=min(minsum,d);ct++;if(d<2*k+2){unsafe++;pats[r]++;if(unsafe<=1500){cout<<"EXC "<<k<<' ';for(int x:ids)cout<<x<<' ';cout<<r[0]<<' '<<r[1]<<' '<<r[2]<<'\n';}}
         return;
      }
      for(int j=i;j<=N-(k-ids.size());j++){ids.push_back(j);fn(j+1,mask|(U(1)<<j));ids.pop_back();}
   };
   fn(0,0);
   cout<<"TOTAL "<<k<<' '<<ct<<' '<<unsafe<<' '<<minsum<<' '<<badcnt[0][k]<<' '<<badcnt[1][k]<<' '<<badcnt[2][k]<<'\n';
   for(auto &[v,c]:pats)cout<<"PATTERN "<<k<<' '<<v[0]<<' '<<v[1]<<' '<<v[2]<<' '<<c<<'\n';
 }
}
