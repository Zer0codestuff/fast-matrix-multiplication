#define D169_LIBRARY
#include "binary425_D169_output_full_tight_affine_replay.cpp"
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),h=stoi(argv[3]),emit=stoi(argv[4]);assert(h>=1&&h<=4);
 vector<uint8_t>rank(1<<20);for(U q=1;q<(1<<20);q++)rank[q]=2*rk(q);
 uint64_t total=0;map<int,int>C;
 for(int k=lo;k<min(n,hi);k++){
   const auto&A=S[k];array<U,20>P{};auto E0=standard(2,0,1);
   for(int j=0;j<32;j++)for(U s=A[j][2];s;s&=s-1){P[low(s)]|=U(1)<<j;E0[low(s)].add(dy(A[j][0],A[j][1],10));}
   U delta=0;V e;for(int f=0;f<20;f++)if(E0[f].hi()>=0){if(delta)assert(E0[f].a==e.a);else e=E0[f];delta|=U(1)<<f;}
   assert(delta);
   U available=~U(0);for(int j=0;j<32;j++)if(A[j][2]==delta)available&=~(1u<<j); // patched factors must be active
   unordered_map<U,int> F;
   U x=0,q=0;bool d0=false;
   for(int i=1;i<(1<<20);i++){
     int p=low(i);x^=P[p];q^=U(1)<<p;
     int margin=wt(x)-rank[q];
     if(!__builtin_parity(q&delta)){
        if(margin<0){d0=true;break;}
        continue;
     }
     if(margin+h<0){d0=true;break;}
     int b=(margin+h)/2;
     if(b<h&&b<wt(x)){auto e=F.find(x);if(e==F.end())F[x]=b;else e->second=min(e->second,b);}
   }
   if(d0){C[0]++;cout<<"clock "<<k<<" delta "<<delta<<" viable 0 banned_all"<<endl;continue;}
   for(auto [X,b]:F)if(!b)available&=~X;
   unordered_set<U> forbid;
   auto build=[&](auto&&self,U X,U cur,int left)->void {
      if(!left){forbid.insert(cur);return;}
      if(wt(X)<left)return;
      for(U z=X;z;z&=z-1){U b=z&-z;self(self,z^b,cur^b,left-1);}
   };
   for(auto [X,b]:F)if(b)build(build,X&available,0,b+1);
   vector<U> W;
   auto scan=[&](auto&&self,U X,U cur,int left)->void{
      if(!left){W.push_back(cur);return;}
      if(wt(X)<left)return;
      for(U z=X;z;z&=z-1){
         U b=z&-z,d=cur^b;bool fine=true;
         for(U u=cur;u;u=(u-1)&cur)if(forbid.contains(u^b)){fine=false;break;}
         if(fine)self(self,z^b,d,left-1);
      }
   };
   scan(scan,available,0,h);
   cout<<"clock "<<k<<" delta "<<delta<<" viable "<<W.size()<<" restrictions "<<F.size()<<" prohibited_subsets "<<forbid.size()<<endl;
   C[W.size()]++;total+=W.size();
   if(int(W.size())<=emit)for(U s:W){
      Alg Q=A;for(U u=s;u;u&=u-1)Q[low(u)][2]^=delta;
      if(replay(Q)){
        cout<<"SUCCESS "<<k<<" delta "<<delta<<" slots "<<s<<endl;
        for(auto t:Q)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
        return 0;
      }
      cout<<"CANDIDATE "<<k<<' '<<delta<<' '<<s<<'\n';
   }
 }
 cout<<"SUMMARY charter_count "<<hi-lo<<" candidate_W "<<total<<endl;
 for(auto [c,n]:C)cout<<c<<' '<<n<<endl;
}
