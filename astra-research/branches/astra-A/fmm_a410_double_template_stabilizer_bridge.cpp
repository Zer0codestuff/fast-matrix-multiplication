#define main a360_old_main
#include "fmm_a360_double_shift_all_shared_kernel_colour_orbits.cpp"
#undef main
struct C {
 std::array<U,64>A{};std::array<bool,64>R{};U mask=0;bool valid=true;
 void add(U x,bool r){while(x){int i=63-__builtin_clzll(x);if(A[i]){x^=A[i];r^=R[i];}else{A[i]=x;R[i]=r;mask|=U(1)<<i;return;}}if(r)valid=false;}
 U sol(U z,bool h)const {for(U s=mask;s;s&=s-1){int i=__builtin_ctzll(s);if((__builtin_popcountll(A[i]&z)&1)^(h&&R[i]))z^=U(1)<<i;}return z;}
};
struct Recipe {unsigned inV[2],inW[2],outV[2],outW[2];};
int main(int argc,char**argv){
 Space A;for(auto&u:A.S)std::cin>>u;
 unsigned n;std::cin>>n;std::vector<Recipe>Z(n);for(auto&x:Z)for(int i=0;i<2;i++)std::cin>>x.inV[i]>>x.inW[i]>>x.outV[i]>>x.outW[i];
 auto start=std::chrono::steady_clock::now();double cap=argc>=2?std::stod(argv[1]):40;int maxP=argc>=3?atoi(argv[2]):4096;auto elapsed=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 std::vector<U>V{0};for(U z:A.S){int sz=V.size();for(int i=0;i<sz;i++)V.push_back(V[i]^z);}vec_colour(A.co,V,0);auto P=maps(A,A,maxP);std::cout<<"maps "<<P.size()<<" seconds "<<elapsed()<<"\n";
 E T;std::array<unsigned,64>Lift{};for(unsigned i=0;i<14;i++){U x=A.S[i];unsigned u=1u<<i;while(x){int h=63-__builtin_clzll(x);if(!T.b[h]){T.add(x);Lift[h]=u;break;}x^=T.b[h];u^=Lift[h];}}
 auto retrieve=[&](U x){unsigned u=0;for(U y=x&T.mask;y;y=x&T.mask){int h=63-__builtin_clzll(y);x^=T.b[h];u^=Lift[h];}return u;};
 std::vector<bool>seen(n,false);unsigned completed=0,left=n,aff=0;std::mt19937_64 rng(410);
 for(auto const&p:P){
  if(elapsed()>cap)break;completed++;
  C base;std::array<std::array<U,8>,128>R{};std::array<bool,128>cached{};std::array<std::array<U,64>,2>E0{};
  std::array<std::array<U,64>,14>Forms{};
  for(int z=0;z<14;z++){
   U x=A.S[z];std::array<U,56>eq{};
   for(int i=0;i<8;i++){
    int u=0;for(int j=0;j<7;j++)u|=((x>>(j*8+i))&1)<<j;u=p[u];if(!u)continue;
    if(!cached[u]){cached[u]=true;for(int j=0;j<8;j++)R[u][j]=T.red(flat(u,1<<j,8));}
    for(int j=0;j<8;j++){
     U dy=flat(u,1<<j,8),t=U(1)<<(i*8+j);
     for(U s=R[u][j];s;s&=s-1)eq[__builtin_ctzll(s)]^=t;
     for(;dy;dy&=dy-1)Forms[z][__builtin_ctzll(dy)]^=t;
    }
   }
   for(U q:eq)base.add(q,false);
  }
  for(unsigned k=0;k<n;k++)if(!seen[k]){
   C D=base;auto w=Z[k];
   for(unsigned mode=0;mode<2;mode++){
    for(unsigned j=0;j<8;j++){U h=0;for(unsigned s=w.inW[mode];s;s&=s-1)h^=U(1)<<(__builtin_ctz(s)*8+j);D.add(h,(w.outW[mode]>>j)&1);}
    for(unsigned i=0;i<14;i++){
     U q=0;
     for(unsigned j=0;j<56;j++)if(par(retrieve(U(1)<<j)&w.outV[mode]))q^=Forms[i][j];
     D.add(q,(w.inV[mode]>>i)&1);
    }
   }
   if(!D.valid)continue;aff++;
   U root=D.sol(0,true);std::vector<U>G;for(U x=~D.mask;x;x&=x-1)G.push_back(D.sol(x&-x,false));unsigned g=G.size();U lim=g<=16?U(1)<<g:4096;
   for(U z=0;z<lim;z++){
    U Q=root,h=g<=16?z:rng()&(g==64?~U(0):(U(1)<<g)-1);
    for(;h;h&=h-1)Q^=G[__builtin_ctzll(h)];
    E J;for(unsigned i=0;i<8;i++)J.add((Q>>(8*i))&255);if(J.r<8)continue;
    seen[k]=true;left--;std::cout<<"bridge "<<k<<" "<<Q;for(unsigned i=0;i<7;i++)std::cout<<" "<<p[1<<i];std::cout<<"\n";break;
   }
  }
  if(!left)break;
 }
 std::cout<<"DONE "<<completed<<" "<<P.size()<<" bridges "<<n-left<<" of "<<n<<" affine_cases "<<aff<<" elapsed "<<elapsed()<<"\n";
}
