#define main F369_ignore_main
#include "F369_circuit_support_branch.cpp"
#undef main
int baseN,K0,uL[3];
long long generated=0,allbad=0,peeled=0;Masks allseed[K],bad[K];std::array<std::array<std::array<int,L>,128>,3> original;
void leg(int j){d=uL[j];col=original[j];}
int rank0(Mask S){Sp J;for(;S;S&=S-1)extend(J,low(S));return J.n;}
template<int P0> int rank_other(Mask S){
  Sp J;
  for(;S;S&=S-1){
    const int jj=low(S);array<int,L>x{};
    for(int k=0;k<d;k++){int w=col[jj][k];if(w>P/2)w-=P;x[k]=(w+P0)%P0;}
    for(int k=0;k<J.n;k++){
       int c=x[J.piv[k]];if(!c)continue;
       for(int r=J.piv[k];r<d;r++)x[r]=(x[r]+(P0-c)*J.e[k][r])%P0;
    }
    int r=0;while(r<d&&!x[r])r++;if(r==d)continue;
    int a=x[r],e=P0-2,i=1;
    while(e){if(e&1)i=i*a%P0;a=a*a%P0;e>>=1;}
    for(int l=r;l<d;l++)x[l]=x[l]*i%P0;
    J.piv[J.n]=r;J.e[J.n]=x;J.n++;
  }
  return J.n;
}
bool rational_coloop(int l,Mask A,int j,int r){
    leg(l);Mask U=A^(Mask(1)<<j);
    return rank0(U)<r && rank_other<257>(U)<r && rank_other<263>(U)<r;
}
void examine(Mask S){
 generated++;
 leg(0);int a=rank0(S);if(a==K0)return;
 int r[3]{a,0,0};leg(1);r[1]=rank0(S);leg(2);r[2]=rank0(S);
 if(r[1]==K0||r[2]==K0){cerr<<"unexpected B/C full";exit(2);}
 allbad++;
 Mask A=S;int kk=K0;
 while(kk>6){
    int rm=-1;
    for(Mask R=A;R&&rm<0;R&=R-1){
       int j=low(R),s=0;
       for(int l=0;l<3;l++){if(r[l]==0)continue;s+=rational_coloop(l,A,j,r[l]);}
       if(s>=2)rm=j;
    }
    if(rm<0)break;
    A^=Mask(1)<<rm;kk--;
    for(int l=0;l<3;l++){leg(l);r[l]=rank0(A);}
 }
 if(kk<=6){peeled++;return;}
 bad[kk].insert(A);
}
Masks unique_packets;
int fill_mode=0;
void fill(Mask S,Mask A,int n,const Sp& V){
 if(!n){if((!fill_mode||V.n<K0)&&unique_packets.insert(S).second)examine(S);return;}
 while(pop(A)>=n){
    const int j=low(A);A&=A-1;
    Sp R=V;
    if(fill_mode){leg(2);extend(R,j);if(n==1&&R.n==K0)continue;}
    fill(S|(Mask(1)<<j),A,n-1,R);
 }
}
void out(Mask x){
 cout<<"[";for(Mask Q=x;Q;){int j=low(Q);Q&=Q-1;cout<<j<<(Q?",":"");}cout<<"]";
}
int main(){
 cin>>K0>>N>>uL[0]>>uL[1]>>uL[2];
 if(K0<7||K0>8||N>=127)return 1;
 for(int i=1;i<P;i++)for(int j=1;j<P;j++)if(i*j%P==1){inv0[i]=j;break;}
 int mx=0;
 for(auto&F:original){int l=&F-&original[0];for(int i=0;i<N;i++){int norm=0;for(int k=0;k<uL[l];k++){
    cin>>F[i][k];int a=F[i][k];if(a>P/2)a-=P;norm+=a*a;
 }mx=max(mx,norm);}}
 if(mx>46)return 3;  // 46^8 < (251*257*263)^2, exact Hadamard/CRT bound.

 array<vector<Mask>,2>T;
 for(auto& F:T){int n;cin>>n;for(int i=0;i<n;i++){int c;cin>>c;Mask m=0;for(int j=0;j<c;j++){int t;cin>>t;m|=Mask(1)<<t;}F.push_back(m);}}
 if(T[1].empty()){fill_mode=1;T[1].push_back(Mask(0));}
 for(Mask s:T[0])for(Mask t:T[1]){
    Mask U=s|t;int n=pop(U);if(n<=K0)allseed[n].insert(U);
 }
 Mask Universe=(Mask(1)<<N)-1;vector<long long> census;
 for(int j=1;j<=K0;j++){
    census.push_back(allseed[j].size());
    for(Mask m:allseed[j]){
       Sp R;
       if(fill_mode){leg(2);for(Mask u=m;u;u&=u-1)extend(R,low(u));}
       fill(m,Universe&~m,K0-j,R);
    }
    cerr<<"finished seed size "<<j<<" BC defective "<<generated<<" ABC "<<allbad<<" exact peels "<<peeled<<"\n";
 }
 cout<<"{\"circuit_union_counts\":[";
 for(int i=0;i<K0;i++)cout<<(i?",":"")<<census[i];
 cout<<"],\"BC_defective\":"<<generated<<",\"ABC_defective\":"<<allbad<<",\"peeled_to_at_most_6\":"<<peeled<<",\"pending\":[";
 bool first=true;for(int j=7;j<=K0;j++)for(Mask m:bad[j]){
    if(!first)cout<<",";first=false;out(m);
 }
 cout<<"]}\n";
}
