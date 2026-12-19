#define D194_LIBRARY
#include "binary425_D194_bulk_rank32_shared_orphan_kernel.cpp"
bool exact_partial(const Alg&T){
 Alg U=T;for(int i=0;i<4;i++)U.push_back({1u<<(2*i+1),1u<<9,1u<<(16+i)});
 return replay(U);
}
#ifndef D196_LIBRARY
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,f=0,emit=stoi(argv[1]);string l;set<Alg>Seen;
 while(getline(cin,l)){
   if(!l.starts_with("CHART "))continue;
   istringstream L0(l);string q;int seed,v,r;L0>>q>>seed>>v>>r;
   Alg T(r);for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   if(r!=32)continue;
   ++n;
   auto K=kernel(T,1,8),L=kernel(T,2,16);
   assert(K.size()==4&&L.size()<=6);
   array<B,8>A{};
   for(int a=0;a<32;a++)for(U u=T[a][0];u;u&=u-1)A[low(u)]|=1ull<<a;
   vector<B>M{0};for(B x:L){int k=M.size();for(int j=0;j<k;j++)M.push_back(M[j]^x);}
   for(B x:M)if(x){
     array<U,4>Z{};
     for(int i=0;i<4;i++)for(int j=0;j<8;j++)Z[i]|=__builtin_parityll(x&K[i]&A[j])<<j;
     for(U c=1;c<4;c++){
       U d=c==1?2:1,inv[4]{0,0,0,0};
       inv[c]=1;inv[d]=2;inv[c^d]=3;
       bool fits=true;U P=0;
       for(int i=0;i<4;i++)for(int j=0;j<4;j++){
          U r=(Z[i]>>(2*j))&3;
          if(r!=0&&r!=c)fits=false;
          if(r==c)P|=1u<<(4*i+j);
       }
       if(!fits||!invertible(P))continue;
       array<B,4>W{};
       for(int i=0;i<4;i++){
         for(U m=1;m<16;m++){U z=0;B w=0;for(U u=m;u;u&=u-1){int j=low(u);z^=(P>>(4*j))&15;w^=K[j];}
            if(z==1u<<i){W[i]=w;break;}}
         assert(W[i]);
       }
       Alg Q;for(int i=0;i<32;i++){
         U a=0,b=0,w=T[i][2];
         for(int j=0;j<4;j++){
           a|=inv[(T[i][0]>>(2*j))&3]<<(2*j);
           U u=((T[i][1]>>j)&1)|(((T[i][1]>>(4+j))&1)<<1);
           b|=U(__builtin_parity(u&c))<<j;
           b|=U(__builtin_parity(u&d))<<(5+j);
           w|=U(bit(W[j],i))<<(16+j);
         }
         b|=U(bit(x,i))<<4;
         assert(a&&b&&w);Q.push_back({a,b,w});
       }
       sort(Q.begin(),Q.end());
       if(!Seen.insert(Q).second)continue;
       assert(exact_partial(Q));++f;
       if(f<=emit){cout<<"PARTIAL "<<seed<<' '<<v<<' '<<c<<" 32"<<'\n';for(auto t:Q)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';}
     }
   }
   if(n%5000==0)cout<<"progress "<<n<<' '<<f<<endl;
 }
 cout<<"SUMMARY "<<n<<" exact_one_color_partials "<<f<<endl;
}
#endif
