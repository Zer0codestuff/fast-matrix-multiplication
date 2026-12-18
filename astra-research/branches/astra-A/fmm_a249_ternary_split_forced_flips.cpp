#include <array>
#include <vector>
#include <algorithm>
#include <random>
#include <chrono>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <cstdint>
#include <stdexcept>
#include <numeric>
#include <cstdlib>
constexpr int MX=63;
using I=uint64_t;
struct Vec {
    std::array<int8_t,MX> x{};
    I h=0,z=0;
};
struct Term {
    std::array<Vec,3> a{};
    int s=0;
};
using State=std::vector<Term>;
std::array<int,3>D,N;
int bound=5,scalarcap=30;
int infill(Vec & v,std::array<int16_t,MX> const& w,int k){
    int g=0,sign=0;
    for(int i=0;i<D[k];i++)if(w[i]){g=std::gcd(g,int(w[i]));if(!sign)sign=w[i]>0?1:-1;}
    if(!g)return 0;
    g*=sign;v={};v.h=0x5ca762b7e142925cULL;
    for(int i=0;i<D[k];i++)if(w[i]){
      int a=w[i]/g;
      if(std::abs(a)>bound)return 0;
      v.x[i]=a;v.z|=I(1)<<i;
      v.h^=I(i*127+a+127)+0x9e3779b97f4a7c15ULL+(v.h<<6)+(v.h>>2);
    }
    return g;
}
int lin(Vec &r,Vec const&a,Vec const&b,int x,int y,int k){
    std::array<int16_t,MX> W{};I v=a.z|b.z;
    while(v){
       int i=__builtin_ctzll(v);v&=v-1;
       W[i]=x*a.x[i]+y*b.x[i];
    }
    return infill(r,W,k);
}
bool equal(Vec const&a,Vec const&b){
    return a.h==b.h&&a.x==b.x;
}
bool verify(State const&S){
    std::vector<int> F(D[0]*D[1]*D[2],0);
    for(auto&t:S)for(I x=t.a[0].z;x;x&=x-1){
       int a=__builtin_ctzll(x);
       for(I y=t.a[1].z;y;y&=y-1){
          int b=__builtin_ctzll(y);
          for(I z=t.a[2].z;z;z&=z-1){
             int c=__builtin_ctzll(z);
             F[(a*D[1]+b)*D[2]+c]+=t.s*int(t.a[0].x[a])*int(t.a[1].x[b])*int(t.a[2].x[c]);
          }
       }
    }
    for(int a=0;a<D[0];a++)for(int b=0;b<D[1];b++)for(int c=0;c<D[2];c++){
      bool yes=(a%N[1]==b/N[2]&&b%N[2]==c/N[0]&&c%N[0]==a/N[1]);
      if(F[(a*D[1]+b)*D[2]+c]!=int(yes))return false;
    }
    return true;
}
State load(const char*path){
    std::ifstream f(path);int r;f>>N[0]>>N[1]>>N[2]>>r;
    for(int k=0;k<3;k++)D[k]=N[k]*N[(k+1)%3];
    if(!f||r<1||r>400||*std::max_element(D.begin(),D.end())>MX)throw std::runtime_error("header");
    State S(r);for(auto&t:S)t.s=1;
    for(int k=0;k<3;k++)for(int j=0;j<r;j++){
        std::array<int16_t,MX> W{};
        for(int i=0;i<D[k];i++){int x;f>>x;W[i]=x;}
        int g=infill(S[j].a[k],W,k);if(!g)throw std::runtime_error("bad input vector");
        S[j].s*=g;
    }
    if(!f||!verify(S))throw std::runtime_error("integer Brent failure in seed");
    return S;
}
void save(State const&S,const char*path){
    if(!verify(S))throw std::runtime_error("integer Brent failure in result");
    std::ofstream out(path);
    out<<N[0]<<" "<<N[1]<<" "<<N[2]<<" "<<S.size()<<"\n";
    for(int k=0;k<3;k++)for(auto&t:S){
       for(int i=0;i<D[k];i++)out<<int(t.a[k].x[i])*(k==2?t.s:1)<<" ";
       out<<"\n";
    }
}
using Pair=std::pair<I,int>;
using Bag=std::array<std::vector<Pair>,3>;
Bag dict(State const&S){Bag R;for(int k=0;k<3;k++){auto&v=R[k];v.reserve(S.size());for(int j=0;j<int(S.size());j++)v.emplace_back(S[j].a[k].h,j);std::sort(v.begin(),v.end());}return R;}
int hcount(Bag const&B,int k,I h){
    auto b=std::lower_bound(B[k].begin(),B[k].end(),Pair(h,-1)),e=std::upper_bound(B[k].begin(),B[k].end(),Pair(h,1000));return e-b;
}
bool scoreTerm(Term const&t){return std::abs(t.s)<=scalarcap&&t.s&&t.a[0].z&&t.a[1].z&&t.a[2].z;}
bool valid_flip(Term &u,Term &v,int k,int a,int b){
    int i=(k+1)%3,j=(k+2)%3;
    Vec w,z;
    int x=lin(w,u.a[i],v.a[i],b,a,i);
    int y=lin(z,v.a[j],u.a[j],b*v.s,-a*u.s,j);
    if(!x||!y)return false;
    if((x*u.s)%b||y%b)return false;
    u.s=x*u.s/b;v.s=y/b;u.a[i]=w;v.a[j]=z;
    return scoreTerm(u)&&scoreTerm(v);
}
bool do_plus(Term &u,Term &v,Term &w,int k,int a,int b){
    int i=(k+1)%3,j=(k+2)%3;
    w=u;w.a[j]=v.a[j];
    Vec B,C,U;
    int x=lin(C,u.a[j],v.a[j],1,-a,j);
    int y=lin(U,v.a[k],u.a[k],1,b,k);
    int z=lin(B,u.a[i],v.a[i],a*u.s,-b*v.s,i);
    if(!x||!y||!z)return false;
    u.s*=x;v.s*=y;w.s=z;
    u.a[j]=C;v.a[k]=U;w.a[i]=B;
    return scoreTerm(u)&&scoreTerm(v)&&scoreTerm(w);
}
void consolidate(State&S,std::vector<int> touch){
    while(!touch.empty()){
       int r=touch.back();touch.pop_back();if(r>=S.size())continue;
       bool any=false;
       for(int j=0;j<(int)S.size();j++)if(j!=r){
          int eq=0,h=-1;for(int k=0;k<3;k++)if(equal(S[r].a[k],S[j].a[k]))eq++;else h=k;
          if(eq<2)continue;
          if(eq==3)h=0;
          Term u=S[r];Vec w;int s=lin(w,u.a[h],S[j].a[h],u.s,S[j].s,h);
          if(!s){
             if(equal(u.a[h],S[j].a[h])&&u.s==-S[j].s){
                 int a=std::min(j,r),b=std::max(j,r);S.erase(S.begin()+b);S.erase(S.begin()+a);
                 for(int &q:touch){if(q==a||q==b)q=1000;else q-=(q>a)+(q>b);}any=true;break;
             }
             continue;
          }
          u.a[h]=w;u.s=s;
          if(!scoreTerm(u))continue;
          int a=std::min(j,r),b=std::max(j,r);S[a]=u;S.erase(S.begin()+b);
          for(int&q:touch){if(q==b)q=1000;else if(q>b)q--;}
          touch.push_back(a);any=true;break;
       }
       (void)any;
    }
}
I key(State const&S){
   I z=0,d=0;
   for(auto&t:S){
      I g=0x866b53f5c2f94811ULL;for(auto&a:t.a){g^=a.h+0x9e3779b97f4a7c15ULL+(g<<6)+(g>>2);}
      d^=g^(g>>11)^(I(t.s)<<23);z+=(g*(I(t.s)+31));
   }
   return z^d;
}
int descr(Term const&t){int l=0;for(auto a:t.a)l+=__builtin_popcountll(a.z);return l;}
int common(Bag const&G,Term const&t,Term const&u){
    int r=0;for(int k=0;k<3;k++)if(!equal(t.a[k],u.a[k]))r+=hcount(G,k,t.a[k].h);return r;
}
using Move=std::array<int,4>;
std::vector<Move> moves(State const&S){
    std::vector<Move>R;
    auto B=dict(S);
    for(int k=0;k<3;k++)for(int i=0;i<int(S.size());i++)for(int j=i+1;j<int(S.size())&&B[k][i].first==B[k][j].first;j++){
       int r=B[k][i].second,s=B[k][j].second;if(!equal(S[r].a[k],S[s].a[k]))continue;
       for(int a:{1,-1}){R.push_back({r,s,k,a});R.push_back({s,r,k,a});}
    }
    return R;
}
bool flip(State&S,Move m){
   int r=m[0],s=m[1],k=m[2],a=m[3];Term u=S[r],v=S[s];
   if(!valid_flip(u,v,k,a,1))return false;
   S[r]=u;S[s]=v;consolidate(S,{r,s});return true;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;bound=1;scalarcap=1;auto start=std::chrono::steady_clock::now();int maxms=std::atoi(argv[3]);
 auto cap=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count()>=maxms;};
 std::ifstream in(argv[1]);std::string file;if(!in)return 2;
 uint64_t tries=0,accepted=0;int seeds=0,best=320;
 while(in>>file){
   if(cap())break;
   State S=load(file.c_str());int n=S.size();std::vector<Move>B=moves(S);uint64_t t0=tries;int finished=1;++seeds;best=std::min(best,n);
   std::stable_sort(B.begin(),B.end(),[&](Move a,Move b){return std::max(a[0],a[1])>std::max(b[0],b[1]);});
   for(auto m:B){
      if(cap()){finished=0;break;}
      if(n>314&&std::max(m[0],m[1])<312)continue;
      State T=S;tries++;
      if(!flip(T,m))continue;
      ++accepted;
      if(int(T.size())<best){best=T.size();std::cout<<"improvement "<<best<<" on "<<file<<" after "<<tries<<"\n";if(best<=313){save(T,argv[2]);return 0;}}
      std::vector<Move>C=moves(T);
      for(auto k:C){
         if(n>314&&int(T.size())==n&&std::max(k[0],k[1])<310&&k[0]!=m[0]&&k[0]!=m[1]&&k[1]!=m[0]&&k[1]!=m[1])continue;
         State U=T;++tries;if(!flip(U,k))continue;
         ++accepted;
         if(int(U.size())<best){best=U.size();std::cout<<"improvement "<<best<<" on "<<file<<" after "<<tries<<" targeted "<<n<<"\n";if(best<=313){save(U,argv[2]);return 0;}}
      }
   }
   std::cout<<"seed "<<seeds<<" "<<file<<" "<<n<<" "<<B.size()<<" "<<tries-t0<<" complete "<<finished<<"\n"<<std::flush;
 }
 std::cout<<"summary "<<best<<" "<<seeds<<" "<<tries<<" "<<accepted<<"\n";
}
