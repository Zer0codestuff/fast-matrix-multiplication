#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
#include <string>

using U=std::uint64_t;
using T=std::array<U,3>;
using S=std::vector<T>;
using Clock=std::chrono::steady_clock;
struct K { U a,b; bool operator==(const K& x)const{return a==x.a&&b==x.b;} };
struct Hash { std::size_t operator()(const K& k)const {
    U x=k.a^((k.b<<23)|(k.b>>41));x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}};
bool nz(const T&t){return t[0]&&t[1]&&t[2];}
bool verify(const S& q,int m,int n,int p){
    for(int a=0;a<m*n;++a)for(int b=0;b<n*p;++b){
        U t=0;for(auto&r:q)if(((r[0]>>a)&1)&&((r[1]>>b)&1))t^=r[2];
        U wanted=a%n==b/p ? (U(1)<<((b%p)*m+a/n)) : U(0);
        if(t!=wanted)return false;
    }
    return true;
}
bool merge(S&s,bool reverse){
    for(int d0=0;d0<3;++d0){
        int d=(reverse?2-d0:d0),i=(d+1)%3,j=(d+2)%3;
        std::unordered_map<K,int,Hash> q;q.reserve(s.size()*2);
        for(int p0=0;p0<(int)s.size();++p0){
            int p=reverse?(int)s.size()-1-p0:p0;
            auto [it,ok]=q.emplace(K{s[p][i],s[p][j]},p);
            if(!ok){int u=it->second;s[u][d]^=s[p][d];s.erase(s.begin()+p);
                if(u>p)--u;
                if(!nz(s[u]))s.erase(s.begin()+u);
                return true;}
        }
    }
    return false;
}
S reduced(S s,bool rev){s.erase(std::remove_if(s.begin(),s.end(),[](auto&x){return !nz(x);}),s.end());while(merge(s,rev)){}return s;}
void flip(S&s,int d,int p,int q){int i=(d+1)%3,j=(d+2)%3;s[p][i]^=s[q][i];s[q][j]^=s[p][j];}
std::vector<std::array<int,3>> adjacent(const S&s,int pivot){
  std::vector<std::array<int,3>> r;
  for(int d=0;d<3;++d)for(int p=0;p<(int)s.size();++p)for(int q=p+1;q<(int)s.size();++q){
    if (pivot>=0 && p!=pivot && q!=pivot)continue;
    if(s[p][d]==s[q][d]){r.push_back({d,p,q});r.push_back({d,q,p});}
  }
  return r;
}
int main(int argc,char**argv){
  try{
    if(argc!=4)throw std::runtime_error("usage input output max_ms");
    int bound=std::stoi(argv[3]);if(bound<100||bound>90000)throw std::runtime_error("invalid bound");
    std::ifstream f(argv[1]);int m,n,p,R;f>>m>>n>>p>>R;
    if(!f||m<1||n<1||p<1||m*n>63||m*p>63||n*p>63||R<1||R>400)throw std::runtime_error("invalid header");
    S t(R);for(auto&x:t){f>>x[0]>>x[1]>>x[2];if(!f||!nz(x))throw std::runtime_error("invalid term");}
    if(!verify(t,m,n,p))throw std::runtime_error("initial Brent failed");
    auto start=Clock::now();
    uint64_t cases=0,firsts=0,seconds=0,neutral=0;bool complete=true;
    auto expired=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now()-start).count()>=bound;};
    auto report=[&](int rank){std::cout << R"({"initial":)" << R << R"(,"rank":)" << rank << R"(,"plus_cases":)" << cases << R"(,"first_flips":)" << firsts << R"(,"second_flips":)" << seconds << R"(,"rank_preserving_neighbors":)" << neutral << R"(,"complete":)" << (complete?"true":"false") << "}\n";};
    auto save=[&](const S&s){if(!verify(s,m,n,p))throw std::runtime_error("candidate Brent failed");
      std::ofstream out(argv[2]);out<<m<<" "<<n<<" "<<p<<" "<<s.size()<<"\n";
      for(auto&a:s)out<<a[0]<<" "<<a[1]<<" "<<a[2]<<"\n";report(s.size());};
    for(int d=0;d<3&&complete;++d)for(int u=0;u<R&&complete;++u)for(int v=0;v<R;++v){
      if(expired()){complete=false;break;} if(u==v||t[u][d]==t[v][d])continue;
      ++cases;S w=t;T e=t[u];e[d]=t[v][d];w[u][d]^=t[v][d];w.push_back(e);
      auto bag=adjacent(w,R);
      for(auto a:bag){
        S x=w;flip(x,a[0],a[1],a[2]);++firsts;
        S z=reduced(x,false);if((int)z.size()<R){save(z);return 0;}
        if((int)z.size()==R){++neutral;continue;}
        // Explore one more flip adjoining the original extra product
        // whenever deterministic reduction has left the rank R+1.
        int last=(int)z.size()-1;
        auto B=adjacent(z,last);
        for(auto b:B){
          if(expired()){complete=false;break;}
          S y=z;flip(y,b[0],b[1],b[2]);++seconds;
          y=reduced(std::move(y),true);
          if((int)y.size()<R){save(y);return 0;}
          if((int)y.size()==R)++neutral;
        }
        if(!complete)break;
      }
    }
    report(R);
  }catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}
}
