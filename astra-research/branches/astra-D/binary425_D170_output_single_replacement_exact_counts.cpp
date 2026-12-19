#define D169_LIBRARY
#include "binary425_D169_output_full_tight_affine_replay.cpp"
struct Forms{
 array<U,20>P{};int r=0;
 bool push(U q,int rhs){
   U x=q+(U(rhs)<<20);
   while(q){int j=31-__builtin_clz(q);
     if(!P[j]){P[j]=x;r++;return true;}
     x^=P[j];q=x&((1u<<20)-1);
   }
   return !(x>>20);
 }
 U point(U free)const{
   for(int j=0;j<20;j++)if(P[j]){
     assert(!((free>>j)&1));U h=P[j]^(U(1)<<j);
     free|=((h>>20)^__builtin_parity(h&free))<<j;
   }
   return free;
 }
};
#ifndef D170_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 vector<uint8_t> rank(1<<20);for(U q=1;q<(1<<20);q++)rank[q]=2*rk(q);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),emit=stoi(argv[3]);
 long long bad2=0,logical=0,plans=0,individual=0;map<int,int>f;
 for(int k=lo;k<min(n,hi);k++){
  const auto&A=S[k];array<U,20>P{};
  for(int j=0;j<32;j++)for(U s=A[j][2];s;s&=s-1)P[low(s)]|=U(1)<<j;
  U x=0,q=0,blocked=0;Forms base;vector<pair<U,U>>Tight;
  int bad=0,maxDef=0,determined=0;
  bool contradictory=false;
  for(int a=1;a<(1<<20);a++){
    int j=low(a);x^=P[j];q^=U(1)<<j;
    int d=rank[q]-wt(x);
    if(d>0){
      ++bad;maxDef=max(d,maxDef);blocked|=x;
      if(d>=2)break;
      if(!base.push(q,1)){contradictory=true;break;}
    }
    else if(d==0)Tight.emplace_back(x,q);
  }
  if(maxDef>=2){cout<<"deficit2 "<<k<<' '<<q<<' '<<x<<' '<<maxDef<<'\n';++bad2;continue;}
  if(contradictory){cout<<"inconsistent "<<k<<' '<<q<<' '<<x<<" bad_before_cut "<<bad<<'\n';++logical;continue;}
  array<Forms,32>F;F.fill(base);
  U keep=~blocked;
  for(auto [mask,q]:Tight)for(U s=mask&keep;s;s&=s-1){
     int j=low(s);
     if(!F[j].push(q,1))keep&=~(U(1)<<j);
  }
  int out=0;long long total=0;
  for(U u=keep;u;u&=u-1){
    int j=low(u);auto& H=F[j];int free=20-H.r;
    long long one=(1<<free)-(!bad?1:0);
    if(H.point(0)==0)one--; // consistent homogeneous zero iff no nonzero RHS at all
    if(one<=0)continue;
    ++out;++plans;total+=one;individual+=one;f[free]++;
    if(one<=emit){
      vector<int>F;
      for(int q=0;q<20;q++)if(!H.P[q])F.push_back(q);
      int c=0;
      for(U h=0;h<(1u<<F.size());h++){
         U x=0;for(U v=h;v;v&=v-1)x|=U(1)<<F[low(v)];
         U w=H.point(x);if(w&&w!=A[j][2]){cout<<"CANDIDATE "<<k<<' '<<j<<' '<<w<<'\n';++c;}
      }
      assert(c==one);
    }
  }
  if(!out)++logical;
  cout<<"record "<<k<<" bad "<<bad<<" tight "<<Tight.size()<<" slots "<<out<<" replacement_count "<<total<<'\n';
  if(k%100==99)cout<<flush;
 }
 cout<<"calibrated "<<bad2<<" deficit2 "<<logical<<" logical_zero "<<plans<<" feasible_slot_profiles "<<individual<<" nontrivial_choices"<<endl;
 for(auto [d,k]:f)cout<<"nullity "<<d<<' '<<k<<endl;
}
#endif
