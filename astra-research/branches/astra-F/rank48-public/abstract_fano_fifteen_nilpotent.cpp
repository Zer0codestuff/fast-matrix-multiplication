// Exhaust or find a factor-direction multiplicity cover with r=15 and all Fano plane profiles.
#include <vector>
#include <array>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
using namespace std;
using u64=uint64_t;
struct Problem{
 int n,planes;
 vector<int> V;
 vector<vector<int>> inc,where,ann;
 vector<array<u64,4>> annmask;
 array<u64,4> tight{};
 vector<array<int,8>> forms;
 array<array<u64,4>,8> allow{};
 array<array<int,8>,16> eval{};
 array<array<int,8>,36> weight{};
 array<array<array<u64,36>,16>,16> OK{};
 array<vector<int>,16> adj;
 int xor_target=0,running_xor=0,min_dir=0;
 int no_special=0;
 array<int,3> web{};
 int tc=0;
 vector<array<int,4>> cost;
 bool nil_cuts(int t){
   if(!tc)return true;
   if(no_special+cost[t][3]>4)return false;
   int remaining=15-take.size()-1;
   int sum=0;
   for(int i=0;i<3;i++){int x=web[i]+cost[t][i];if(x>60)return false;sum+=x;}
   if(sum+8*remaining>180)return false;
   return true;
 }
 vector<pair<int,vector<int>>> orbits;
 long long arc_reject=0;
 vector<int> take;
 array<uint8_t,256> unsupported{},limit{};
 array<uint8_t,128> count{};
 long long nodes=0,found=0,fail_weight=0,limit_nodes;
 bool stopped=false,success=false;
 Problem(int m):limit_nodes(m){}
 void profiles(array<int,8>&C,int i,int left){
    if(i==8){
      if(left)return;
      for(int u=1;u<8;u++){
        int w=0;for(int v=0;v<8;v++)if(__builtin_parity(unsigned(u&v)))w+=C[v];
        if(w<8)return;
      }
      forms.push_back(C);return;
    }
    for(int k=0;k<=min(left,i?3:1);k++){C[i]=k;profiles(C,i+1,left-k);}
 }
 void read(){
    cin>>n>>planes;assert(n==255&&planes==16);
    for(int x=1;x<256;x++){int r;cin>>r;limit[x]=15-r;}
    for(int i=0;i<planes;i++){
       array<int,3>A;for(int &x:A)cin>>x;
       for(int u=0;u<8;u++)for(int j=0;j<3;j++)if(u>>j&1)eval[i][u]^=A[j];
    }
    where.assign(planes*8,{});inc.assign(n,{});V.resize(n);ann.resize(n);annmask.resize(n);
    for(int i=0;i<n;i++){
      cin>>V[i];
      for(int x=1;x<256;x++)if(!__builtin_parity(unsigned(x&V[i]))){ann[i].push_back(x);annmask[i][x/64]|=u64(1)<<(x%64);}
      for(int j=0;j<planes;j++){int q;cin>>q;assert(0<=q&&q<=7);q=8*j+q;inc[i].push_back(q);where[q].push_back(i);}
    }
    array<int,8>C{};profiles(C,0,15);assert(forms.size()==36);
    int n_orbits;
    if(cin>>n_orbits)for(int i=0;i<n_orbits;i++){
       int z,nr;cin>>z>>nr;vector<int> reps(nr);for(int &x:reps)cin>>x;orbits.emplace_back(z,reps);
    }
    if(cin>>tc){
       assert(tc==3);cost.resize(n);
       for(auto & row:cost)for(int &x:row)cin>>x;
       for(auto & row:cost)assert(row[0]+row[1]+row[2]>=8);
    }
    for(unsigned i=0;i<forms.size();i++)for(int j=0;j<8;j++)for(int k=0;k<=forms[i][j];k++)allow[j][k]|=u64(1)<<i;
    for(unsigned z=0;z<forms.size();z++)for(int u=1;u<8;u++)
       for(int v=1;v<8;v++)if(__builtin_parity(unsigned(u&v)))weight[z][u]+=forms[z][v];
    for(int a=0;a<planes;a++)for(int b=0;b<planes;b++)if(a!=b){
       vector<pair<int,int>> common;
       for(int u=1;u<8;u++)for(int v=1;v<8;v++)if(eval[a][u]==eval[b][v])common.emplace_back(u,v);
       if(common.empty())continue;
       adj[a].push_back(b);
       for(unsigned t=0;t<forms.size();t++)for(unsigned s=0;s<forms.size();s++){
           bool ok=true;for(auto [u,v]:common)if(weight[t][u]!=weight[s][v])ok=false;
           if(ok)OK[a][b][t]|=u64(1)<<s;
       }
    }
 }
 bool eligible(int t,const array<u64,16>&state){
    if(V[t]<min_dir)return false;
    for(int q:inc[t]){int k=count[q]+1;if(k>=4||!(state[q/8]&allow[q%8][k]))return false;}
    return low_bound_ok(t)&&nil_cuts(t);
 }
 bool low_bound_ok(int t){
    for(int j=0;j<4;j++)if(annmask[t][j]&tight[j])return false;
    return true;
 }
 void add(int v,int d){
   running_xor^=V[v];
   if(tc){for(int i=0;i<3;i++)web[i]+=d*cost[v][i];no_special+=d*cost[v][3];}
   for(int q:inc[v])count[q]+=d;
   for(int x:ann[v]){
      if(unsupported[x]==limit[x])tight[x/64]^=u64(1)<<(x%64);
      unsupported[x]+=d;
      if(unsupported[x]==limit[x])tight[x/64]^=u64(1)<<(x%64);
   }
   if(d==1)take.push_back(v);else{assert(take.back()==v);take.pop_back();}
 }
 array<u64,16> changed(int v,array<u64,16> state){
   for(int q:inc[v])state[q/8]&=allow[q%8][count[q]];
   return state;
 }
 bool refine(array<u64,16>&st){
    for(auto x:st)if(!x)return false;
    bool modified;
    do{
       modified=false;
       for(int a=0;a<planes;a++)for(int b:adj[a]){
          u64 S=st[b],R=0;
          while(S){int p=__builtin_ctzll(S);S&=S-1;R|=OK[b][a][p];}
          u64 w=st[a]&R;
          if(!w)return false;
          if(w!=st[a]){st[a]=w;modified=true;}
       }
    }while(modified);
    return true;
 }
 bool walk(const array<u64,16>&state);
 bool use(const vector<int>&pool,unsigned start,int left,const array<u64,16>&state){
    if(!left)return walk(state);
    for(unsigned i=start;i<pool.size();i++){
       int a=pool[i];
       if(take.size()==14&&(running_xor^V[a])!=xor_target)continue;
       if(!eligible(a,state)||!low_bound_ok(a)){fail_weight++;continue;}
       add(a,1);
       bool ok=use(pool,i,left-1,changed(a,state));
       add(a,-1);if(ok||stopped)return ok;
    }
    return false;
 }
 void start(){
    if(orbits.empty())for(int w=1;w<=256;w++)orbits.emplace_back(w%256,vector<int>{0});
    for(auto & [z,reps]:orbits){
      if(success||stopped)break;
      xor_target=z;
      array<u64,16> base{};
      for(int p=0;p<planes;p++)for(unsigned f=0;f<forms.size();f++){
         bool ok=true;for(int u=1;u<8;u++)if((weight[f][u]&1)!=__builtin_parity(unsigned(xor_target&eval[p][u])))ok=false;
         if(ok)base[p]|=u64(1)<<f;
      }
      if(!refine(base)){cout<<"parity_case "<<z<<" rejected by profile intersections\n";continue;}
      for(int v:reps){
         if(success||stopped)break;
         min_dir=v;auto start=base;
         if(v){
            assert(V[v-1]==v);
            if(!eligible(v-1,start))continue;
            add(v-1,1);start=changed(v-1,start);
         }
         if(refine(start)){
            int k=0;for(int i=1;i<planes;i++)if(__builtin_popcountll(start[i])<__builtin_popcountll(start[k]))k=i;
            for(u64 w=start[k];w&&!success&&!stopped;w&=w-1){
               array<u64,16> st=start;st[k]=w&(-w);walk(st);
            }
         }
         if(v)add(v-1,-1);
      }
      cout<<"parity_case "<<z<<" complete "<<(!stopped&&!success)<<" cumulative nodes "<<nodes<<'\n';cout.flush();
    }
 }
};
bool Problem::walk(const array<u64,16>&original){
    array<u64,16>state=original;
    if(!refine(state)){arc_reject++;return false;}
    if(stopped)return false;
    if(++nodes>limit_nodes){stopped=true;return false;}
    if(take.size()==15){
       int independent_xor=0;for(int u:take)independent_xor^=V[u];
       assert(running_xor==independent_xor&&independent_xor==xor_target);
       if(tc){for(int x:web)assert(x<=60);assert(no_special<=4);}
       for(int i=0;i<planes;i++){
         assert(state[i]!=0);int p=__builtin_ctzll(state[i]);for(int j=0;j<8;j++)assert(count[8*i+j]==forms[p][j]);
       }
       found++;success=true;cout<<"solution";for(int v:take)cout<<' '<<V[v];cout<<'\n';cout.flush();return true;
    }
    int cell=-1,best=INT_MAX,need=0;vector<int> pool;
    for(int i=0;i<planes*8;i++){
       int low=-1,high=-1;
       u64 v=state[i/8];assert(v!=0);
       for(int k=0;k<4;k++)if((v&allow[i%8][k])==v)low=k;
       for(int k=0;k<4;k++)if(v&allow[i%8][k])high=k;
       assert(low>=count[i]&&low<=high);
       if(low==high&&low>count[i]){
          vector<int>a;
          for(int t:where[i])if(eligible(t,state))a.push_back(t);
          if(a.empty())return false;
          int z=int(a.size()),t=low-count[i],s=t==1?z:t==2?z*(z+1)/2:z*(z+1)*(z+2)/6;
          if(s<best){best=s;cell=i;need=t;pool=a;if(s==1)break;}
       }
    }
    assert(cell>=0);
    return use(pool,0,need,state);
}
int main(int argc,char**argv){
 Problem p(argc>1?stoi(argv[1]):1000000);p.read();p.start();
 cout<<"nodes "<<p.nodes<<" feasible "<<p.found<<" rejected_partial "<<p.fail_weight<<" last_xor "<<p.xor_target<<" direction_min "<<p.min_dir<<" arc_reject "<<p.arc_reject<<" complete_no_solution "<<(!p.stopped&&!p.success)<<"\n";
}
