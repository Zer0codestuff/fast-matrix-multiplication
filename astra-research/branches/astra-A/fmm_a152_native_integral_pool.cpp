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
I termkey(Term const&t){
   I g=0x5ca92f11a3ea511ULL;
   for(auto&a:t.a)g^=a.h+0x9e3779b97f4a7c15ULL+(g<<6)+(g>>2);
   return g^(I(t.s)<<24);
}
int distance(State const&A,State const&B){
   std::unordered_set<I> H;
   for(auto&t:A)H.insert(termkey(t));
   int n=0;for(auto&t:B)n+=!H.count(termkey(t));
   return n;
}
int main(int argc,char**argv){
   if(argc!=6)return 2;
   int cap=std::atoi(argv[3]),ms=std::atoi(argv[4]);std::mt19937_64 g(std::stoull(argv[5]));
   auto pick=[&](int n){return int(g()%n);};
   auto start=std::chrono::steady_clock::now();
   auto ago=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count();};
   State seed=load(argv[1]);State S=seed,best=seed;std::vector<State> pool{seed},kept{seed};
   std::unordered_set<I> H{key(seed)};int flips=0,plus=0,nonternary=0,restarts=0,stop=0,step=0,rk0=seed.size();
   for(;step<cap&&(step%128||ago()<ms);step++){
       if(++stop>400 || (S.size()>best.size()+1&&stop>180)){stop=0;S=pool[pick(pool.size())];restarts++;}
       auto G=dict(S);std::vector<std::array<int,3>> bag;
       for(int k=0;k<3;k++)for(int i=0;i<(int)G[k].size();i++)for(int j=i+1;j<(int)G[k].size()&&G[k][i].first==G[k][j].first;j++){
          int a=G[k][i].second,b=G[k][j].second;if(equal(S[a].a[k],S[b].a[k])){bag.push_back({a,b,k});bag.push_back({b,a,k});}
       }
       if(S.size()<=best.size()+1 && (bag.empty()||pick(32)==0)){
          int r=pick(S.size()),s=pick(S.size()),k=pick(3);if(r==s||equal(S[r].a[k],S[s].a[k]))continue;
          Term u=S[r],v=S[s],w;
          if(!do_plus(u,v,w,k,pick(2)?1:-1,pick(2)?1:-1))continue;
          S[r]=u;S[s]=v;S.push_back(w);consolidate(S,{r,s,int(S.size()-1)});++plus;
       }else{
          if(bag.empty()){stop=1000;continue;}
          int score=-1000,found=0;Term U,V;std::array<int,3> I0;int choices[6]={1,-1,2,-2,1,-1};
          for(int j=0;j<4;j++){
             auto x=bag[pick(bag.size())];auto u=S[x[0]],v=S[x[1]];int a=choices[pick(6)],b=1;
             if(pick(7)==0){a=pick(2)?1:-1;b=2;}
             if(!valid_flip(u,v,x[2],a,b))continue;
             int sc=common(G,u,S[x[0]])*5+common(G,v,S[x[1]])*5-(descr(u)+descr(v))/9;
             if(sc>score){score=sc;U=u;V=v;I0=x;found=(std::abs(a)>1||b!=1)?2:1;}
          }
          if(!found)continue;
          S[I0[0]]=U;S[I0[1]]=V;consolidate(S,{I0[0],I0[1]});++flips;nonternary+=(found==2);
       }
       if(S.size()<best.size()){
          save(S,argv[2]);best=S;std::cout<<"certified "<<best.size()<<" "<<step<<std::endl;break;
       }
       if(S.size()==best.size()&&H.insert(key(S)).second){
          if(kept.size()<15 && step>2500 && pick(5500)==0){
             int d=1000;for(auto&t:kept)d=std::min(d,distance(t,S));
             if(d>=7){
                std::string f=std::string(argv[2])+"-pool-"+std::to_string(kept.size())+".txt";
                save(S,f.c_str());kept.push_back(S);
                std::cout<<"variant "<<kept.size()-1<<" "<<step<<" "<<d<<std::endl;
             }
          }
          if(pool.size()<100)pool.push_back(S);else if(pick(9)==0)pool[pick(pool.size())]=S;
       }
   }
   std::cout<<"{\"rank\":"<<best.size()<<",\"seed_rank\":"<<rk0<<",\"iterations\":"<<step<<",\"flips\":"<<flips<<",\"nonternary_parameters\":"<<nonternary<<",\"plus\":"<<plus<<",\"restarts\":"<<restarts<<",\"pool\":"<<kept.size()-1<<",\"elapsed_ms\":"<<ago()<<"}"<<std::endl;
}
