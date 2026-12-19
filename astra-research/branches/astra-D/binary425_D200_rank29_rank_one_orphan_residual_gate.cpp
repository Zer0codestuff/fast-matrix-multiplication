#define D194_LIBRARY
#include "binary425_D194_bulk_rank32_shared_orphan_kernel.cpp"
struct Forms{
 array<U,29>P{};
 void add(U u){while(u){int j=31-__builtin_clz(u);if(P[j])u^=P[j];else{P[j]=u;return;}}}
 U rem(U x){U y=0;while(x){int j=31-__builtin_clz(x);if(P[j])x^=P[j];else{x^=1u<<j;y|=1u<<j;}}return y;}
};
vector<array<U,3>> bases3(int n){
 vector<array<U,3>>V;
 for(U a=1;a<(1u<<n);a++)for(U b=1;b<(1u<<n);b++)if(b!=a)
  for(U c=1;c<(1u<<n);c++)if(c!=a&&c!=b&&c!=(a^b))V.push_back({a,b,c});
 return V;
}
void run(Alg &T,int s,int v,int &pass){
 const auto K0=kernel(T,1,8);assert(K0.size()==3);
 array<U,8>A{};array<U,16>W{};
 for(int j=0;j<29;j++){
    for(U t=T[j][0];t;t&=t-1)A[low(t)]|=1u<<j;
    for(U t=T[j][2];t;t&=t-1)W[low(t)]|=1u<<j;
 }
 array<U,8>K{};for(U u=1;u<8;u++)for(U q=u;q;q&=q-1)K[u]^=U(K0[low(q)]);
 static const auto B=bases3(3);assert(B.size()==168);
 set<U>seen;int c0=0;
 for(auto G:bases3(4)){
    U mask=1;for(U u=1;u<8;u++){U z=0;for(U q=u;q;q&=q-1)z^=G[low(q)];mask|=1u<<z;}
    if(!seen.insert(mask).second)continue;
    array<U,6>A0{};
    for(int j=0;j<3;j++)for(U q=G[j];q;q&=q-1)for(int c=0;c<2;c++)A0[2*j+c]^=A[2*low(q)+c];
    for(U u=0;u<64;u++){
       int p=u?low(u):-1;
       array<U,6>L{},R{};int n=0;
       for(int j=0;j<6;j++)if(j!=p){
          L[n]=A0[j];R[n]=1u<<j;
          if((u>>j)&1){L[n]^=A0[p];R[n]^=1u<<p;}n++;
       }
       Forms F;
       for(int j=0;j<n;j++)for(U w:W)F.add(w&L[j]);
       array<array<U,6>,8>M{};
       for(int i=1;i<8;i++)for(int j=0;j<n;j++)M[i][j]=F.rem(K[i]&L[j]);
       for(auto B0:B){
          ++c0;int bad=0;array<U,29>P{};
          for(int i=0;i<3;i++)for(int j=0;j<n;j++){
             U row=M[B0[i]][j],rhs=(R[j]>>(2*i))&3;
             while(row){int a=31-__builtin_clz(row);if(P[a]){U q=P[a];row^=q&((1u<<29)-1);rhs^=q>>29;}
                 else{P[a]=row+(rhs<<29);break;}}
             if(!row)bad|=rhs;
          }
          if(!bad){++pass;cout<<"ORPHAN_GATE "<<s<<' '<<v<<" physical "<<G[0]<<' '<<G[1]<<' '<<G[2]<<" line "<<u<<" kernel "<<B0[0]<<' '<<B0[1]<<' '<<B0[2]<<'\n';}
       }
    }
 }
 assert(c0==15*64*168&&seen.size()==15);
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,pass=0;string l;
 while(getline(cin,l)){
   if(!l.starts_with("CHART "))continue;
   istringstream L(l);string q;int seed,v,r;L>>q>>seed>>v>>r;assert(r>=28&&r<=32);
   Alg T(r);
   for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   if(r!=29)continue;assert(exact28(T));++n;
   run(T,seed,v,pass);
 }
 cout<<"SUMMARY "<<n<<" gate_assignments "<<n*15*64*168<<" passed "<<pass<<endl;
}
