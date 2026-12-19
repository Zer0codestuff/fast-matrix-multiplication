#include <iostream>
#include <fstream>
#include <array>
#include <cstdint>
#include <vector>
#include <unordered_set>
#include <algorithm>
#include <string>
using namespace std;
using u=uint64_t;
struct Seq{ array<uint32_t,16>V{};bool operator==(const Seq&o)const{return V==o.V;}};
u mix(u x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
struct H{size_t operator()(const Seq&s)const{u h=2139687;for(int i=0;i<16;i+=2)h=mix(h^(u(s.V[i])<<32)^s.V[i+1]);return h;}};
struct B{
 u v[3]{};
 void set(int i){v[i>>6]|=1ull<<(i&63);}
 int hi()const{for(int j=2;j>=0;j--)if(v[j])return 64*j+63-__builtin_clzll(v[j]);return -1;}
 B& operator^=(const B&w){for(int j=0;j<3;j++)v[j]^=w.v[j];return *this;}
};
int N,D[3],O[3];uint32_t masks[3];
uint32_t fac(uint32_t x,int h){return (x&masks[h])>>O[h];}
B matrix(uint32_t a,uint32_t b,int d){
 B r;for(uint32_t x=a;x;x^=x&-x)for(uint32_t y=b;y;y^=y&-y)r.set(__builtin_ctz(x)*d+__builtin_ctz(y));return r;
}
int main(int argc,char**argv){
 if(argc<5)return 1;
 size_t cap=stoull(argv[1]);ofstream menu(argv[2]),win(argv[3]);const bool quad=string(argv[4])=="quad";const int goalh=argc>5?atoi(argv[5]):-1;const uint32_t goal=argc>6?strtoul(argv[6],nullptr,10):0;
 cin>>N>>D[0]>>D[1]>>D[2];if(N>16||D[0]+D[1]+D[2]>32)return 3;
 O[0]=0;O[1]=D[0];O[2]=D[0]+D[1];for(int h=0;h<3;h++)masks[h]=((1ull<<D[h])-1)<<O[h];
 Seq start;for(int j=0;j<N;j++){uint32_t x,y,z;cin>>x>>y>>z;start.V[j]=x|(y<<O[1])|(z<<O[2]);}
 sort(start.V.begin(),start.V.begin()+N);
 unordered_set<Seq,H>S;S.reserve(min(cap,size_t(2300000)));vector<const Seq*>Q;Q.reserve(min(cap,size_t(2300000)));Q.push_back(&*S.insert(start).first);
 unordered_set<uint32_t> closed[3],open2[3],open3[3],pairs[3];
 size_t moves=0;bool capped=false;int maxrep=0;
 auto witness=[&](const Seq&V,int h,unsigned dep,const string&why){
   win<<why<<' '<<h<<' '<<dep<<'\n';
   for(int i=0;i<N;i++)win<<fac(V.V[i],0)<<' '<<fac(V.V[i],1)<<' '<<fac(V.V[i],2)<<'\n';
   win<<flush;
 };
 auto install=[&](Seq X){
    moves++;
    for(int i=0;i<N;i++)for(int h=0;h<3;h++)if(!(X.V[i]&masks[h])){witness(X,-1,0,"empty");return true;}
    sort(X.V.begin(),X.V.begin()+N);
    for(int i=1;i<N;i++)if(X.V[i]==X.V[i-1]){witness(X,-1,0,"equal-triple");return true;}
    if(S.size()>=cap){if(!S.count(X))capped=true;return false;}
    auto [p,b]=S.insert(X);if(b)Q.push_back(&*p);return false;
 };
 auto sub=[&](const Seq&X,int h,int i,int j){return ((X.V[i]^X.V[j])&masks[h]);};
 for(size_t u0=0;u0<Q.size();u0++){
   if(u0%100000==0)cerr<<"frontier "<<u0<<'/'<<Q.size()<<" moves "<<moves<<endl;
   const Seq&X=*Q[u0];
   for(int h=0;h<3;h++){
      int a=(h+1)%3,b=(h+2)%3;B E[192]{};unsigned C[192]{};
      for(int i=0;i<N;i++){
        uint32_t x=fac(X.V[i],a),y=fac(X.V[i],b);
        if(goalh==h&&fac(X.V[i],h)==goal){witness(X,h,i,"contact-factor");cerr<<"contact at "<<u0<<" slot "<<i<<endl;return 0;}closed[h].insert(fac(X.V[i],h));pairs[h].insert((x<<D[b])|y);
        B z=matrix(x,y,D[b]);unsigned q=1u<<i;int p;
        while((p=z.hi())>=0){if(!C[p]){E[p]=z;C[p]=q;break;}z^=E[p];q^=C[p];}
        if(p<0){witness(X,h,q,"paired-dependence");return 0;}
      }
   }
   for(int h=0;h<3;h++){
      int a=(h+1)%3,b=(h+2)%3;
      for(int i=0;i<N;i++){
        int r=1;for(int j=i+1;j<N;j++)if(!sub(X,h,i,j))r++;
        maxrep=max(maxrep,r);
        for(int j=i+1;j<N;j++)if(!sub(X,h,i,j)){
           for(int t=0;t<2;t++){
             int p=t?j:i,q=t?i:j;Seq Z=X;
             Z.V[p]^=X.V[q]&masks[a];Z.V[q]^=X.V[p]&masks[b];
             if(install(Z))return 0;
           }
           for(int r:{a,b}){
              int s=3-h-r;uint32_t v=sub(X,r,i,j);if(!v)continue;
              if(goalh==r&&(v>>O[r])==goal){witness(X,r,unsigned(i|(j<<8)|(h<<16)),"contact-open2");cerr<<"open contact at "<<u0<<" pair "<<i<<" "<<j<<endl;return 0;}open2[r].insert(v>>O[r]);
              for(int k=0;k<N;k++)if((X.V[k]&masks[r])==v){
                 uint32_t p=sub(X,h,i,k);
                 if(!p)continue; // ordinary common-axis rebasing suffices.
                 open3[h].insert(p>>O[h]);
                 int I[3]={i,j,k};
                 for(int g:I){
                    Seq Z=X;Z.V[g]=(X.V[g]&masks[s])|p|v;
                    for(int t:I)if(t!=g)Z.V[t]^=X.V[g]&masks[s];
                    if(install(Z))return 0;
                 }
              }
           }
        }
      }
   }
   if(quad){
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)for(int l=k+1;l<N;l++){
      int I[4]={i,j,k,l};
      for(int h=0;h<3;h++){
        int a=(h+1)%3,b=(h+2)%3;uint32_t p[4],q[4];
        bool da=false,db=false;
        for(int e=0;e<4;e++){
          p[e]=fac(X.V[I[e]],a);q[e]=fac(X.V[I[e]],b);
          for(int f=0;f<e;f++){da|=p[e]==p[f];db|=q[e]==q[f];}
        }
        if(!da&&!db)continue;
        if((p[0]==p[1]&&p[1]==p[2]&&p[2]==p[3])||(q[0]==q[1]&&q[1]==q[2]&&q[2]==q[3]))continue;
        uint32_t C[64]{};for(int i0=0;i0<4;i0++)for(uint32_t z=p[i0];z;z^=z&-z)C[__builtin_ctz(z)]^=q[i0];
        uint32_t aa=0,bb=0;bool ok=true;
        for(int r=0;r<D[a];r++)if(C[r]){if(!bb)bb=C[r];if(bb!=C[r]){ok=false;break;}aa|=1u<<r;}
        if(!ok||!aa)continue; // paired independence already checked.
        uint32_t p0=(aa<<O[a])|(bb<<O[b]);
        for(int g:I){
           Seq Z=X;Z.V[g]=(X.V[g]&masks[h])|p0;
           for(int u:I)if(u!=g)Z.V[u]^=X.V[g]&masks[h];
           if(install(Z))return 0;
        }
      }
    }
   }
 }
 cerr<<"states "<<Q.size()<<" moves "<<moves<<" maxrep "<<maxrep<<" capped "<<capped<<endl;
 for(int h=0;h<3;h++){
   for(auto z:closed[h])menu<<"closed "<<h<<' '<<z<<'\n';
   for(auto z:open2[h])menu<<"open2 "<<h<<' '<<z<<'\n';
   for(auto z:open3[h])menu<<"open3 "<<h<<' '<<z<<'\n';
   for(auto z:pairs[h])menu<<"pair "<<h<<' '<<z<<'\n';
 }
}
