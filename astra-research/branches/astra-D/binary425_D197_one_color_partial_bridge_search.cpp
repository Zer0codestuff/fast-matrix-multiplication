#define D196_LIBRARY
#include "binary425_D196_rank32_one_color_partial_generation.cpp"
bool lift_missing(Alg A,Alg& O){
 assert(A.size()<=32);
 const int h=1;
 V miss;for(int i=0;i<4;i++)miss.set((2*i+1)*20+16+i);
 E Q;for(int j=0;j<int(A.size());j++)Q.add(dy(A[j][0],A[j][2],20),1ull<<j);
 B x=0;
 if(Q.solve(miss,x)){
    O=A;for(B u=x;u;u&=u-1)O[low(u)][1]^=1u<<9;
    assert(replay(O));return true;
 }
 if(A.size()==32)return false;
 V residual=Q.rem(miss);
 array<array<V,20>,8>P{};
 for(int i=0;i<8;i++)for(int j=0;j<20;j++){V z;z.set(i*20+j);P[i][j]=Q.rem(z);}
 array<V,20>L{};U a=0;
 for(int k=1;k<256;k++){
    int j=low(k);a^=1u<<j;
    E H;for(int j0=0;j0<20;j0++){L[j0].add(P[j][j0]);H.add(L[j0],1ull<<j0);}
    B c=0;if(!H.solve(residual,c))continue;
    B sol=0;assert(Q.solve(miss^dy(a,U(c),20),sol));
    O=A;for(B s=sol;s;s&=s-1)O[low(s)][1]^=1u<<9;
    O.push_back({a,1u<<9,U(c)});assert(O.size()<=32&&replay(O));return true;
 }
 return false;
}
#ifndef D197_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0;vector<Alg>S;
 string l;
 while(getline(cin,l)){
   if(!l.starts_with("PARTIAL "))continue;
   istringstream L0(l);string q;int seed,v,c,r;L0>>q>>seed>>v>>c>>r;assert(r==32);
   Alg T(32);for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   S.push_back(T);
 }
 int lo=stoi(argv[1]),hi=stoi(argv[2]),steps=stoi(argv[3]),mode=stoi(argv[4]);mt19937 rnd(stoi(argv[5]));
 cout<<"BANK "<<S.size()<<" lo "<<lo<<" hi "<<hi<<" mode "<<mode<<endl;
 uint64_t checked=0;set<Alg>neutral;int small=0,dead=0,maxg=0;
 auto emit=[&](int i,int step,const Alg&O){
    cout<<"SUCCESS "<<i<<' '<<step<<" rank "<<O.size()<<endl;
    for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
 };
 for(int i=lo;i<min(hi,int(S.size()));i++){
    auto A=S[i];assert(exact_partial(A));
    vector<array<int,3>>M;Alg O;unordered_set<B> seen;
    auto try_=[&](const Alg&T,int step){
       if(!seen.insert(scheme_hash(T)).second)return false;
       ++checked;small+=T.size()<32;
       if(lift_missing(T,O)){emit(i,step,O);return true;}
       return false;
    };
    if(try_(A,0))return 0;
    moves(A,M);maxg=max(maxg,int(M.size()));
    if(!M.size())continue;
    for(auto J:M){
      if(J[2]!=1)continue;
      for(int k=0;k<2;k++){
         Alg Q=A;flip(Q,J,k);
         if(try_(Q,1))return 0;
      }
    }
    if(mode>=1){
      for(auto J:M)for(int k=0;k<2;k++){
         Alg Q=A;flip(Q,J,k);
         vector<array<int,3>>M2;moves(Q,M2);
         for(auto K:M2)if(K[2]==1)for(int r=0;r<2;r++){Alg R=Q;flip(R,K,r);if(try_(R,2))return 0;}
      }
    }
    if(mode>=2){
      auto T=A;vector<array<int,3>>M;
      for(int s=0;s<steps;s++){
         if(s%64==0)T=A;
         if(!moves(T,M)){T=A;moves(T,M);if(M.empty())break;}
         auto J=M[rnd()%M.size()];if(J[2]!=1&&(rnd()&1))J=M[rnd()%M.size()];
         flip(T,J,rnd()&1);
         if(J[2]==1||T.size()<32)if(try_(T,s+3))return 0;
      }
    }
    if(i%100==99)cout<<"progress "<<i<<' '<<checked<<" smaller "<<small<<" max_moves "<<maxg<<endl;
 }
 cout<<"SUMMARY checked "<<checked<<" smaller "<<small<<" max_moves "<<maxg<<endl;
}
#endif
