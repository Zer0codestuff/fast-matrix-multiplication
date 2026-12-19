#define D197_LIBRARY
#include "binary425_D197_one_color_partial_bridge_search.cpp"
using Plane=pair<U,U>;
using Flags=array<B,4>;
vector<Plane> planes;
vector<Flags> perpendicular;
vector<vector<int>> cut_by_u(256);
void setup(){
 for(U a=1;a<256;a++)for(U b=a+1;b<256;b++)if((a^b)>b){
   planes.emplace_back(a,b);Flags S{};
   for(U u=1;u<256;u++)if(!__builtin_parity(u&a)&&!__builtin_parity(u&b)){
      S[u/64]|=1ull<<(u%64);cut_by_u[u].push_back(planes.size()-1);
   }
   perpendicular.push_back(S);
 }
 assert(planes.size()==10795);
}
uint64_t tested_plane=0,passed_plane=0,pairs=0,touched=0,pass_empty=0;
array<uint64_t,10> stages{};
bool test(const Alg&A,Alg&O){
 assert(A.size()==30);
 // Scalar necessary conditions on every direction orthogonal to the potential
 // two-dimensional output-row span of the rank-two correction.
 vector<U>bad;Flags Bads{};
 array<U,256>rest{};
 for(U u=1;u<256;u++){
   U M=0;for(int i=0;i<4;i++)M|= ((u>>(2*i+1))&1)<<(16+i);
   if(!M)continue;
   array<U,20>E{};
   for(auto t:A)if(__builtin_parity(t[0]&u)){
      U x=t[2];
      while(x){int i=31-__builtin_clz(x);if(E[i])x^=E[i];else{E[i]=x;break;}}
   }
   for(U x=M;x;){int i=31-__builtin_clz(x);if(!E[i]){bad.push_back(u);Bads[u/64]|=1ull<<(u%64);break;}x^=E[i];}
 }
 stages[min<size_t>(9,bad.size()/4)]++;
 int surv=0;
 V miss;for(int i=0;i<4;i++)miss.set((2*i+1)*20+16+i);
 for(int j=0;j<int(planes.size());j++){
    auto P=perpendicular[j];
    if((P[0]&Bads[0])||(P[1]&Bads[1])||(P[2]&Bads[2])||(P[3]&Bads[3]))continue;
    tested_plane++;surv++;
    auto [a,b]=planes[j];
    // Choose six coordinate functionals on the quotient. Dotting them with
    // A gives a 6-bit word; coefficient row is twenty-bit W.
    U span[8]{},us[6]{};int n=0;
    for(int q=0;q<4;q++)for(B s=P[q];s;s&=s-1){
      U u=64*q+low(s),x=u;
      for(;x;){int k=31-__builtin_clz(x);if(span[k])x^=span[k];else{span[k]=x;us[n++]=u;break;}}
    }
    assert(n==6);
    auto Q=[&](U x){U z=0;for(int i=0;i<6;i++)z|=U(__builtin_parity(x&us[i]))<<i;return z;};
    E S;
    for(int i=0;i<int(A.size());i++)S.add(dy(Q(A[i][0]),A[i][2],20),1ull<<i);
    V M;for(int i=0;i<4;i++)M.add(dy(Q(1u<<(2*i+1)),1u<<(16+i),20));
    B y=0;if(!S.solve(M,y))continue;
    passed_plane++;
    V T=miss;for(B s=y;s;s&=s-1){auto t=A[low(s)];T.add(dy(t[0],t[2],20));}
    U x=0,z=0;
    for(int w=0;w<20;w++){
       U v=0;for(int u=0;u<8;u++)v|=U(bit(T.a[(20*u+w)/64],(20*u+w)%64))<<u;
       assert(v==0||v==a||v==b||v==(a^b));
       if(v==a||v==(a^b))x|=1u<<w;
       if(v==b||v==(a^b))z|=1u<<w;
    }
    O=A;for(B s=y;s;s&=s-1)O[low(s)][1]^=1u<<9;
    if(x)O.push_back({a,1u<<9,x});if(z)O.push_back({b,1u<<9,z});
    assert(O.size()<=32&&replay(O));return true;
 }
 if(!surv)pass_empty++;
 return false;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,n30=0,lo=stoi(argv[1]),hi=stoi(argv[2]),emit=stoi(argv[3]); string l;setup();
 while(getline(cin,l)){
   if(!l.starts_with("PARTIAL "))continue;
   istringstream L0(l);string q;int seed,v,c,r;L0>>q>>seed>>v>>c>>r;
   Alg T(r);for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   ++n;if(r!=30)continue;
   int J=n30++;if(J<lo)continue;if(J>=hi)break;assert(exact_partial(T));
   Alg W0;
   if(test(T,W0)){
     cout<<"SUCCESS "<<seed<<' '<<v<<' '<<c<<" rank "<<W0.size()<<'\n';
     for(auto t:W0)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
     return 0;
   }
   if((J+1)%emit==0){cout<<"progress "<<J+1<<" total "<<n<<" tested_plane "<<tested_plane<<" zero_candidates "<<pass_empty<<endl;}
 }
 cout<<"SUMMARY partials "<<n<<" rank30 "<<n30<<" tested_plane "<<tested_plane<<" passed_plane "<<passed_plane<<" zero_candidates "<<pass_empty<<endl;
 for(auto n:stages)cout<<n<<' ';cout<<endl;
}
