#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <string>
#include <cstdint>
#include <chrono>
#include <random>
#include <deque>
using U=uint64_t;
struct E{std::array<U,64>b{};int r=0;
 U red(U x)const{for(int j=63;j>=0;--j)if(b[j]&&(x>>j&1))x^=b[j];return x;}
 bool add(U x){x=red(x);if(!x)return false;b[63-__builtin_clzll(x)]=x;++r;return true;}
};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
struct R{std::array<U,4>B{};int score=0,occ=0,ra=0;bool operator<(R const&a)const{return std::array<int,3>{score,occ,ra}<std::array<int,3>{a.score,a.occ,a.ra};}};
int main(int argc,char**argv){
 int m,n,r,sets;std::cin>>m>>n>>r>>sets;E A;std::vector<U>S(r);for(auto&x:S){std::cin>>x;A.add(x);}if(A.r!=r)return 3;
 std::unordered_map<U,std::vector<U>> D;D.reserve(64000);std::vector<U>Q,heavy,positive;
 for(int u=1;u<(1<<m);u++)for(int v=1;v<(1<<n);v++){U w=flat(u,v,n);D[A.red(w)].push_back(w);}
 for(auto const&it:D)if(it.first){Q.push_back(it.first);if(it.second.size()>1)positive.push_back(it.first);if(it.second.size()>3)heavy.push_back(it.first);}
 std::sort(Q.begin(),Q.end());std::sort(positive.begin(),positive.end());std::sort(heavy.begin(),heavy.end());
 std::vector<std::vector<U>> base;for(int t=0;t<sets;t++){int d;std::cin>>d;std::vector<U>s(d);for(U&v:s)std::cin>>v;base.push_back(s);}
 std::mt19937_64 g(1202405);uint64_t limit=argc>=2?std::stoull(argv[1]):1000000;double cap=argc>=3?std::stod(argv[2]):35.;
 auto start=std::chrono::steady_clock::now();
 R best{};std::vector<R>beam(1);std::unordered_set<U>seen;seen.reserve(4096);
 auto eval=[&](R &a,bool emit){
    E Q0;for(U v:a.B)Q0.add(v);if(Q0.r!=4)return false;
    E K,J;int present=0;std::array<U,16>S0{};std::vector<U>keep;
    for(int q=0;q<16;q++){
       if(q)S0[q]=S0[q&(q-1)]^a.B[__builtin_ctz(q)];
       auto s=D.find(S0[q]);if(s==D.end())continue;
       present++;J.add(S0[q]);
       for(U y:s->second)if(K.add(y)&&emit)keep.push_back(y);
    }
    a.score=K.r-J.r;a.occ=present;a.ra=K.r;
    if(emit){
       std::cout<<"best "<<a.score<<" "<<a.occ<<" "<<a.ra;for(U v:a.B)std::cout<<" "<<v;std::cout<<"\n";
       if(a.score==r){for(U s:S)if(K.red(s))std::abort();std::cout<<"WIN "<<keep.size()<<"\n";for(U y:keep)std::cout<<"basis "<<y<<"\n";}
    }
    return true;
 };
 uint64_t accepted=0,tests=0;int restarts=0;R curr{};
 for(uint64_t t=0;t<limit;t++){
    if(t%2048==0&&std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>cap)break;
    R now=curr;
    if(t%160==0||!curr.ra){
       ++restarts;
       for(int j=0;j<4;j++){
          U v=g()%100;if(v<18)now.B[j]=heavy[g()%heavy.size()];else if(v<57)now.B[j]=positive[g()%positive.size()];else if(v<80)now.B[j]=Q[g()%Q.size()];else {auto const&b=base[g()%base.size()];now.B[j]=b[g()%b.size()];}
       }
    }else{
       int kt=1+(g()%8==0)+(g()%23==0);
       for(int k=0;k<kt;k++){
          U w=g()%100,u=0;
          if(w<16)u=heavy[g()%heavy.size()];else if(w<58)u=positive[g()%positive.size()];else if(w<83)u=Q[g()%Q.size()];else if(w<90){auto const&b=base[g()%base.size()];u=b[g()%b.size()];}else{u=Q[g()%Q.size()]^now.B[g()%4];}
          now.B[g()%4]=u;
       }
    }
    if(!eval(now,false))continue;++tests;
    if(best<now){best=now;eval(best,true);if(best.score==r){std::cout<<"done "<<t+1<<" "<<tests<<" "<<accepted<<" "<<restarts<<"\n";return 0;}}
    if(!(now<curr)||t%160==0||(now.score+1>=curr.score&&g()%18==0)||g()%169==0){curr=now;++accepted;}
 }
 std::cout<<"done "<<tests<<" "<<accepted<<" "<<restarts<<" best "<<best.score<<"\n";
}
