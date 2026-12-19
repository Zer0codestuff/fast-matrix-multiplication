#define D170_LIBRARY
#include "binary425_D170_output_single_replacement_exact_counts.cpp"
#include <bitset>
struct Bits {
 vector<B> V;
 int n=0;
 Bits():V(1<<14){}
 bool has(U p)const{return (V[p>>6]>>(p&63))&1;}
 void set(U p){V[p>>6]|=B(1)<<(p&63);}
 int wt0()const {int z=0;for(auto u:V)z+=wt(u);return z;}
 int cap(Bits& U0){int z=0;for(int k=0;k<int(V.size());k++){V[k]&=U0.V[k];z+=wt(V[k]);}return z;}
};
bool eq(const Forms&F,U q){
 for(U p:F.P)if(p&&__builtin_parity(p&q)!=(p>>20))return false;
 return true;
}
void mark(Bits& Y,const Bits&Z,const Forms& H,int nz){
 const int dim=20-H.r;
 if((1<<dim)>3*nz){
  for(int j=0;j<int(Z.V.size());j++)for(B s=Z.V[j];s;s&=s-1){
    U u=(j<<6)+low(s);if(!Y.has(u)&&eq(H,u))Y.set(u);
  }
  return;
 }
 vector<U>V{H.point(0)};
 for(int j=0;j<20;j++)if(!H.P[j]){
    U v=H.point(U(1)<<j)^V[0];int n=V.size();V.reserve(2*n);
    for(int k=0;k<n;k++)V.push_back(V[k]^v);
 }
 for(U a:V)if(Z.has(a))Y.set(a);
}
int side(Bits&Z,const Forms&H,int n0,int change,int which,const vector<tuple<U,U,Cut*>>&J){
 if(J.empty())return n0;
 Bits Y;int hits=0;
 for(int a=1;a<(which==0?256:1024);a++){
    Forms H1=H;bool pass=true;
    for(auto [q,active,c]:J){
      int z=(which==0?c->A[a]:c->B0[a]);
      if(z>=0)continue;
      if(((active>>change)&1)||!H1.push(q,1)){pass=false;break;}
    }
    if(!pass)continue;
    if(H1.r==H.r)return n0;
    mark(Y,Z,H1,n0);hits++;
 }
 if(!hits)return 0;
 return Z.cap(Y);
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<Alg>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==32);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=U(x)<<k;}}
 assert(cin);
 vector<uint8_t> rank(1<<20);for(U q=1;q<(1<<20);q++)rank[q]=2*rk(q);
 int lo=stoi(argv[1]),hi=stoi(argv[2]),emit=stoi(argv[3]),mindim=stoi(argv[4]);
 uint64_t before=0,after=0,slots=0;unordered_map<U,unique_ptr<Cut>>Cache;
 for(int k=lo;k<min(n,hi);k++){
   const auto&A=S[k];array<U,20>P{};
   for(int j=0;j<32;j++)for(U s=A[j][2];s;s&=s-1)P[low(s)]|=U(1)<<j;
   U x=0,q=0,blocked=0;Forms base;vector<pair<U,U>>Tight;
   bool reject=false;
   for(int a=1;a<(1<<20);a++){
     int j=low(a);x^=P[j];q^=U(1)<<j;
     int d=rank[q]-wt(x);
     if(d>0){
       if(d>=2||!base.push(q,1)){reject=true;break;}
       blocked|=x;
     }else if(d==0)Tight.emplace_back(x,q);
   }
   if(reject)continue;
   array<Forms,32>F;F.fill(base);
   U keep=~blocked;
   for(auto [mask,q]:Tight)for(U s=mask&keep;s;s&=s-1){int j=low(s);if(!F[j].push(q,1))keep&=~(1u<<j);}
   if(!keep)continue;
   array<vector<tuple<U,U,Cut*>>,32>J;
   for(auto [m,q]:Tight){
     if(!Cache.contains(q))Cache[q]=make_unique<Cut>(q);
     for(U u=m;u;u&=u-1)J[low(u)].emplace_back(q,m,Cache.at(q).get());
   }
   for(U wave=keep;wave;wave&=wave-1){
     int j=low(wave);auto&H=F[j];int dim=20-H.r;
     if(dim<mindim)continue;
     // Prioritize slots with the most undroppable tight constraints;
     // no pruning depends on the order.
     vector<int>ord;for(int i=0;i<32;i++)ord.push_back(i);
     sort(ord.begin(),ord.end(),[&](int a,int b){
       auto score=[&](int k){int s=0;for(auto [q,m,c]:J[k])s+=((m>>j)&1);return s;};
       return score(a)>score(b);
     });
     Bits Z;vector<U>L{H.point(0)};
     for(int t=0;t<20;t++)if(!H.P[t]){U q=H.point(U(1)<<t)^L[0];int n=L.size();L.reserve(2*n);for(int l=0;l<n;l++)L.push_back(L[l]^q);}
     int n0=0;for(U u:L)if(u&&u!=A[j][2]){Z.set(u);n0++;}
     int n1=n0;before+=n0;slots++;
     for(int a:ord){if(!n1)break;
       for(int l=0;l<2;l++){n1=side(Z,H,n1,j,l,J[a]);if(!n1)break;}}
     after+=n1;
     cout<<"replay "<<k<<' '<<j<<" nullity "<<dim<<" from "<<n0<<" to "<<n1<<endl;
     if(n1&&n1<=emit)for(int t=0;t<int(Z.V.size());t++)for(B u=Z.V[t];u;u&=u-1)cout<<"CANDIDATE "<<k<<' '<<j<<' '<<((t<<6)+low(u))<<'\n';
   }
 }
 cout<<"SUMMARY "<<slots<<" slots from "<<before<<" to "<<after<<" nontrivial choices Cache "<<Cache.size()<<endl;
}
