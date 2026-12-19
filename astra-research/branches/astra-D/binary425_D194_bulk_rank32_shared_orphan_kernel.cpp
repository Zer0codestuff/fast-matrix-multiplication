#define D181_LIBRARY
#include "binary425_D181_rank28_physical_column_projection.cpp"
#include <fstream>
#include <sstream>
vector<B> kernel(const Alg&T,int k,int w){
 E A;vector<B>K;
 for(int j=0;j<int(T.size());j++){
    V p=dy(T[j][0],T[j][k],w);B r=0;
    if(A.solve(p,r))K.push_back((1ull<<j)^r);
    else A.add(p,1ull<<j);
 }
 return K;
}
U squeeze(U a,int c){
 U Z=0;for(int i=0;i<4;i++)Z|=((a>>(2*i+c))&1)<<i;return Z;
}
bool invertible(U p){
 U V=1;for(int i=0;i<4;i++){
    U q=(p>>(4*i))&15;if((V>>q)&1)return false;
    U z=V;for(U s=V;s;s&=s-1)z|=1u<<(low(s)^q);V=z;
 }
 return true;
}
bool lift32(Alg&T,int&R,int&S,Alg& O,int& adds){
 auto K=kernel(T,1,8),L=kernel(T,2,16);
 R=32-K.size();S=32-L.size();assert(K.size()==4&&L.size()<=6);
 array<B,8>A{};
 for(int n=0;n<32;n++) for(U u=T[n][0];u;u&=u-1)A[low(u)]|=1ull<<n;
 vector<B>M{0};for(B x:L){int n=M.size();for(int i=0;i<n;i++)M.push_back(M[i]^x);}
 array<map<U,B>,2>D0;
 for(B x:M)if(x){
   array<U,2>p{};
   for(int i=0;i<4;i++){
     U s=0;for(int j=0;j<8;j++)s|=__builtin_parityll(x&K[i]&A[j])<<j;
     for(int c=0;c<2;c++)p[c]|=squeeze(s,c)<<(4*i);
   }
   for(int c=0;c<2;c++)if(!p[1-c]&&invertible(p[c]))D0[c][p[c]]=x;
 }
 adds=D0[0].size()+D0[1].size();
 for(auto [p,x]:D0[0]){
   if(!D0[1].contains(p))continue;B y=D0[1][p];array<B,4>W{};
   for(int i=0;i<4;i++){
     for(U m=1;m<16;m++){
        U z=0;B w=0;
        for(U t=m;t;t&=t-1){int j=low(t);z^=(p>>(4*j))&15;w^=K[j];}
        if(z==(1u<<i)){W[i]=w;break;}
     }
     assert(W[i]);
   }
   O=T;
   for(int i=0;i<32;i++){
     U a=T[i][1];O[i][1]=(a&15)|((a>>4)<<5)|(U(bit(x,i))<<4)|(U(bit(y,i))<<9);
     for(int j=0;j<4;j++)O[i][2]|=U(bit(W[j],i))<<(16+j);
   }
   assert(replay(O));return true;
 }
 return false;
}
#ifndef D194_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0;map<pair<int,int>,int>C;int adds=0;
 string l;
 while(getline(cin,l)){
   if(!l.starts_with("CHART "))continue;
   istringstream L(l);string q;int seed,v,r;L>>q>>seed>>v>>r;assert(r>=28&&r<=32);
   Alg T(r);
   for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   if(r!=32)continue;
   Alg O;int R,S,A;bool good=lift32(T,R,S,O,A);adds+=A;
   ++C[{R,S}];++n;
   if(good){cout<<"SUCCESS "<<seed<<' '<<v<<" rank "<<O.size()<<endl;for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;}
   if(n%2000==0)cout<<"progress "<<n<<" invertible_one_color_maps "<<adds<<endl;
 }
 cout<<"SUMMARY "<<n<<" no_witness invertible_one_color_maps "<<adds<<endl;for(auto [k,v]:C)cout<<k.first<<' '<<k.second<<' '<<v<<endl;
}
#endif
