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
using Z=uint64_t;
struct T { Z x=0,y=0; };
T neg(T a){return {a.y,a.x};}
T sum(T a,T b){Z n=a.x|a.y,m=b.x|b.y;return {(a.x&~m)|(b.x&~n)|(a.y&b.y),(a.y&~m)|(b.y&~n)|(a.x&b.x)};}
int val(T a,int i){return (a.x>>i&1)+2*(a.y>>i&1);}
int first(T a){return __builtin_ctzll(a.x|a.y);}
bool nz(T a){return a.x|a.y;}
T mul(T a,int c){return c==0?T{}:c==1?a:neg(a);}
bool operator==(T a,T b){return a.x==b.x&&a.y==b.y;}
bool operator!=(T a,T b){return !(a==b);}
bool operator<(T a,T b){return a.x==b.x?a.y<b.y:a.x<b.x;}
T can(T a){return !nz(a)||val(a,first(a))==1?a:neg(a);}
using Term=std::array<T,3>;
using Scheme=std::vector<Term>;
std::array<int,3>D;
Term canon(Term t){
    for(auto x:t)if(!nz(x))return {};
    for(int k=0;k<2;k++)if(!(t[k]==can(t[k]))){t[k]=neg(t[k]);t[2]=neg(t[2]);}
    return t;
}
void canon(Scheme &S){
    for(auto&t:S)t=canon(t);
    S.erase(std::remove_if(S.begin(),S.end(),[](auto t){return !nz(t[0]);}),S.end());
    std::sort(S.begin(),S.end());
}
T outer(T a,T b,int m,int n){
    T q;
    for(int i=0;i<m;i++){
        auto r=mul(b,val(a,i));q.x|=r.x<<(n*i);q.y|=r.y<<(n*i);
    }
    return q;
}
void verify(Scheme const&A,Scheme const&B){
    std::vector<T> u(D[0]),v(D[0]);
    auto cv=[&](auto &w,auto const&S){for(auto t:S){T R=outer(t[1],t[2],D[1],D[2]);for(int i=0;i<D[0];i++)w[i]=sum(w[i],mul(R,val(t[0],i)));}};
    cv(u,A);cv(v,B);if(u!=v)throw std::runtime_error("tensor mismatch");
}
bool cut(Scheme &S,int k,std::mt19937_64&g){
    int i=(k+1)%3,j=(k+2)%3,n=S.size(),r=0;
    T B[64]={},W[64]={};
    for(int a=0;a<n;a++){
        T x=outer(S[a][i],S[a][j],D[i],D[j]),y{Z(1)<<a,0};
        while(nz(x)){
            int q=first(x),c=val(x,q);
            if(!nz(B[q])){ B[q]=mul(x,c);W[q]=mul(y,c);++r;goto independent; }
            x=sum(x,mul(B[q],3-c));y=sum(y,mul(W[q],3-c));
        }
        if(!nz(y))throw std::runtime_error("zero relation");
        {
            int p=g()%__builtin_popcountll(y.x|y.y);Z m=y.x|y.y;
            while(p--)m&=m-1;
            int b=__builtin_ctzll(m),c=val(y,b);
            for(int q=0;q<n;q++)if(q!=b)S[q][k]=sum(S[q][k],mul(S[b][k],(3-c)*val(y,q)%3));
            S.erase(S.begin()+b);
            canon(S);return true;
        }
        independent:;
    }
    return false;
}
int pairrank(Scheme const&S,int k){
    int i=(k+1)%3,j=(k+2)%3,r=0;T B[64]={};
    for(auto t:S){
        T x=outer(t[i],t[j],D[i],D[j]);
        while(nz(x)){
          int q=first(x),c=val(x,q);
          if(!nz(B[q])){ B[q]=mul(x,c);++r;break; }
          x=sum(x,mul(B[q],3-c));
        }
    }
    return r;
}
int pressure(Scheme const&S,int goal){
    int z=0,m=100;
    for(int k=0;k<3;k++){
       int r=pairrank(S,k);
       z+=r;m=std::min(m,r);
    }
    return 17*(3*goal-z)+42*(goal-m);
}
int sharing(Scheme const&S){
    int h=0;
    for(int i=0;i<(int)S.size();i++)for(int j=0;j<i;j++)
       for(int k=0;k<3;k++)h+=can(S[i][k])==can(S[j][k]);
    return h;
}
int height(Scheme const&S){
    int h=0;for(auto t:S)for(auto x:t)h+=__builtin_popcountll(x.x|x.y);
    return h;
}
Z key(Scheme const&S){
    Z h=0xd56abb5ca479e129ULL;for(auto t:S)for(auto x:t)for(auto a:{x.x,x.y}){
       h^=a+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);h=(h<<17)|(h>>47);
    }return h;
}
void flip(Scheme&S,int r,int s,int k,int t){
    int i=(k+1)%3,j=(k+2)%3;auto u=S[r],v=S[s];
    if(can(u[k])!=can(v[k]))throw std::runtime_error("not common");
    int a=val(u[k],first(u[k])),b=val(v[k],first(v[k]));
    u[k]=can(u[k]);v[k]=u[k];u[j]=mul(u[j],a);v[j]=mul(v[j],b);
    u[i]=sum(u[i],mul(v[i],t));v[j]=sum(v[j],mul(u[j],3-t));
    S[r]=u;S[s]=v;canon(S);
}
void plus(Scheme&S,int r,int s,int k,int t){
    Term v=S[r];v[k]=mul(S[s][k],t);S[r][k]=sum(S[r][k],neg(v[k]));
    S.push_back(v);canon(S);
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    std::ifstream f(argv[1]);int R;
    f>>D[0]>>D[1]>>D[2]>>R;
    if(!f||R<1||R>24)return 3;
    Scheme seed(R);for(auto&t:seed)for(auto&u:t)f>>u.x>>u.y;
    if(!f)return 4;
    canon(seed);std::mt19937_64 rng(std::stoull(argv[4]));
    int cap=std::atoi(argv[3]),maxms=60000;auto start=std::chrono::steady_clock::now();
    auto ago=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count();};
    auto pick=[&](int n){return (int)(rng()%n);};
    Scheme best=seed,S=seed;std::vector<Scheme> pool{seed};
    std::unordered_set<Z> seen{key(S)};
    int ns=0,steps=0,charge=0,mplus=0,mflip=0,drop=0,grace=0;
    while(steps<cap&&(steps%128!=0||ago()<maxms)){
        if(charge>=320 || (S.size()>best.size()+1&&charge>=80)){
            S=pool[pick(pool.size())];charge=0;grace=0;ns++;
        }
        steps++;charge++;
        std::vector<std::array<int,3>> bag;
        for(int r=0;r<(int)S.size();r++)for(int s=0;s<r;s++)for(int k=0;k<3;k++)
            if(can(S[r][k])==can(S[s][k])){bag.push_back({r,s,k});bag.push_back({s,r,k});}
        if(S.size()<=best.size()+1 && (bag.empty()||pick(33)==0)){
            int r=pick(S.size()),s=pick(S.size()),k=pick(3),t=1+pick(2);
            if(r==s||can(S[r][k])==can(S[s][k]))continue;
            plus(S,r,s,k,t);++mplus;grace=5+pick(18);
        }else{
            if(bag.empty()){charge=500;continue;}
            if(pick(5)==0){
              auto q=bag[pick(bag.size())];flip(S,q[0],q[1],q[2],1+pick(2));
            }else{
              int score=-1000;Scheme next;
              for(int i=0;i<4;i++){
                 Scheme v=S;auto q=bag[pick(bag.size())];flip(v,q[0],q[1],q[2],1+pick(2));
                 int h=pressure(v,best.size())+sharing(v)-height(v)/25-(int(v.size())-int(S.size()))*100;
                 if(h>score){score=h;next=std::move(v);}
              }
              S=std::move(next);
            }
            ++mflip;
        }
        if(grace)grace--;
        if(S.size()>best.size()+1 || (!grace && (S.size()>best.size()||pick(6)==0))){
            int k=pick(3);
            for(int i=0;i<3;i++)if(cut(S,(i+k)%3,rng)){++drop;break;}
        }
        if(S.size()<best.size()){
           verify(S,seed);best=S;pool={best};seen.clear();
           std::cout<<"marked "<<steps<<" "<<best.size()<<std::endl;
           if(best.size()<=11)break;
        }
        if(S.size()==best.size()&&seen.insert(key(S)).second){
           if(pool.size()<100)pool.push_back(S);else if(pick(6)==0)pool[pick(pool.size())]=S;
        }
    }
    verify(best,seed);
    std::ofstream out(argv[2]);out<<D[0]<<" "<<D[1]<<" "<<D[2]<<" "<<best.size()<<"\n";
    for(auto t:best){for(auto u:t)out<<u.x<<" "<<u.y<<" ";out<<"\n";}
    std::cout<<"{\"rank\":"<<best.size()<<",\"steps\":"<<steps<<",\"plus\":"<<mplus<<",\"flips\":"<<mflip<<",\"drops\":"<<drop<<",\"elapsed_ms\":"<<ago()<<"}"<<std::endl;
}
