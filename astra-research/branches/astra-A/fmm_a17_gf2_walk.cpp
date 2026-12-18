#define main finite_plus_main
#include "fmm_a16_plus_gf2.cpp"
#undef main
#include <random>
#include <unordered_set>

U canon(const S&s){
   S q=s;std::sort(q.begin(),q.end());
   U h=0x44f70b1cf71ea773ULL;
   for(auto&a:q)for(U x:a){
      h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);
      h=(h<<17)|(h>>47);
   }
   return h;
}
int main(int argc,char**argv){
   try {
     if(argc!=5)throw std::runtime_error("input output max_ms seed");
     int bound=std::stoi(argv[3]);U seed=std::stoull(argv[4]);if(bound<100||bound>90000)throw std::runtime_error("invalid bound");
     std::ifstream f(argv[1]);int m,n,p,R;f>>m>>n>>p>>R;
     if(!f||m<1||n<1||p<1||m*n>63||m*p>63||n*p>63||R<1||R>400)throw std::runtime_error("invalid header");
     S t(R);for(auto&x:t){f>>x[0]>>x[1]>>x[2];if(!f||!nz(x))throw std::runtime_error("invalid term");}
     if(!verify(t,m,n,p))throw std::runtime_error("initial Brent failed");
     std::mt19937_64 g(seed);
     auto rnd=[&](int size){return (int)(g()%size);};
     auto start=Clock::now();
     auto expired=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now()-start).count()>=bound;};
     std::vector<S> pool{t};
     std::unordered_set<U> seen{canon(t)};
     S s=t;uint64_t total=0,plus=0,flips=0,resets=0,near=0,unique=1;
     int charge=0,minrank=R;
     while(!expired()){
       ++total;
       if(charge>=1200 || (s.size()>t.size()&&charge>=320)){s=pool[rnd((int)pool.size())];charge=0;++resets;}
       ++charge;
       std::vector<std::array<int,3>> bag;
       std::array<std::unordered_map<U,std::vector<int>>,3> bucket;
       for(int k=0;k<3;++k){
          bucket[k].reserve(s.size()*2);
          for(int i=0;i<(int)s.size();++i)bucket[k][s[i][k]].push_back(i);
          for(auto&row:bucket[k])if(row.second.size()>=2)
             for(int u:row.second)for(int v:row.second)if(u!=v)bag.push_back({k,u,v});
       }
       if ((int)s.size()<=R+1 && (bag.empty() || (charge%63==0 && rnd(4)<3) || rnd(500)==0)){
          int d=rnd(3),u=rnd((int)s.size()),v=rnd((int)s.size());
          if(u==v||s[u][d]==s[v][d])continue;
          T e=s[u];e[d]=s[v][d];s[u][d]^=s[v][d];s.push_back(e);++plus;
          auto A=adjacent(s,(int)s.size()-1);
          if(!A.empty()){auto a=A[rnd((int)A.size())];flip(s,a[0],a[1],a[2]);++flips;}
       }else{
          if(bag.empty()){s=pool[rnd((int)pool.size())];charge=0;++resets;continue;}
          std::array<int,3> a=bag[rnd((int)bag.size())];int best=-1;
          int tries=rnd(4)==0?1:4;
          for(int q=0;q<tries;++q){
             auto b=bag[rnd((int)bag.size())];int d=b[0],i=(d+1)%3,j=(d+2)%3,u=b[1],v=b[2];
             int score=(int)bucket[i].count(s[u][i]^s[v][i])+(int)bucket[j].count(s[v][j]^s[u][j]);
             if(score>best){a=b;best=score;}
          }
          flip(s,a[0],a[1],a[2]);++flips;
       }
       s=reduced(std::move(s),rnd(2)==0);
       if((int)s.size()<=R){
          ++near;minrank=std::min(minrank,(int)s.size());
          if((int)s.size()<R){
             if(!verify(s,m,n,p))throw std::runtime_error("candidate Brent failed");
             std::ofstream out(argv[2]);out<<m<<" "<<n<<" "<<p<<" "<<s.size()<<std::endl;
             for(auto&a:s)out<<a[0]<<" "<<a[1]<<" "<<a[2]<<std::endl;
             break;
          }
          U h=canon(s);if(seen.insert(h).second){
             ++unique;if(pool.size()<32)pool.push_back(s);else if(rnd(7)==0)pool[rnd((int)pool.size())]=s;
          }
       }
     }
     std::cout<<R"({"seed":)"<<seed<<R"(,"initial":)"<<R<<R"(,"rank":)"<<minrank<<R"(,"steps":)"<<total<<R"(,"plus":)"<<plus<<R"(,"flips":)"<<flips<<R"(,"resets":)"<<resets<<R"(,"rank_R_visits":)"<<near<<R"(,"distinct_rank_R":)"<<unique<<"}\n";
   }catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}
}
