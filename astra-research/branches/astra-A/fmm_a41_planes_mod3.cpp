#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
#include <unordered_map>
#include <stdexcept>
#include <functional>
using U=std::uint64_t;
struct T{U a=0,b=0;bool operator==(const T&t)const{return a==t.a&&b==t.b;}};
struct H{size_t operator()(const T&t)const {U x=t.a^((t.b<<27)|(t.b>>37));x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}};
T neg(T x){return{x.b,x.a};}
T add(T x,T y,U m){U a=m^(x.a|x.b),b=m^(y.a|y.b);return{(x.a&b)|(a&y.a)|(x.b&y.b),(x.b&b)|(a&y.b)|(x.a&y.a)};}
T nor(T x){auto z=x.a|x.b;return (z&(-z)&x.b)?neg(x):x;}
int sign(T x,int k){return ((x.a>>k)&1)?1:(((x.b>>k)&1)?2:0);}
int rank(const std::vector<T>&a,U m){
  std::vector<std::pair<U,T>> d;
  for(auto x:a){
    for(auto [i,z]:d){if(x.a&i)x=add(x,neg(z),m);else if(x.b&i)x=add(x,z,m);}
    auto z=x.a|x.b;if(z)d.push_back({z&(-z),nor(x)});
  }return (int)d.size();
}
using VV=std::array<T,64>;
VV tens(T x,T y,int m,int n){
  VV q{};
  for(int i=0;i<m;++i){int u=sign(x,i);if(!u)continue;
     for(int j=0;j<n;++j){int v=sign(y,j);if(!v)continue;
       int z=i*n+j;
       if(u==v)q[z/64].a|=U(1)<<(z%64);else q[z/64].b|=U(1)<<(z%64);
     }}
  return q;
}
int prod_rank(const std::vector<VV>&M,const std::vector<int>&I,int lim){
  std::vector<std::tuple<int,U,VV>> B;
  for(auto k:I){
    VV x=M[k];
    for(auto&[w,i,v]:B){
      int a=(x[w].a&i)?1:((x[w].b&i)?2:0);
      if(a)for(int j=0;j<lim;++j)x[j]=add(x[j],a==1?neg(v[j]):v[j],~U(0));
    }
    for(int w=0;w<lim;++w){U q=x[w].a|x[w].b;if(q){
        U i=q&(-q);if(i&x[w].b)for(int j=0;j<lim;++j)x[j]=neg(x[j]);
        B.emplace_back(w,i,x);break;
    }}
  }return (int)B.size();
}
int main(int argc,char**argv){
  try{
    if(argc!=4&&argc!=5)throw std::runtime_error("input output max_ms [support]");
    const int target=argc==5?std::stoi(argv[4]):6;
    if(target<6||target>7)throw std::runtime_error("support");
    int bound=std::stoi(argv[3]);if(bound<100||bound>90000)throw std::runtime_error("bound");
    std::ifstream f(argv[1]);int m,n,R;f>>m>>n>>R;
    if(!f||m<1||m>63||n<1||n>63||R<1||R>400)throw std::runtime_error("header");
    std::vector<T>X(R),Y(R);std::vector<VV>M;
    std::unordered_map<T,int,H> D;std::vector<T>S;std::vector<std::vector<int>>G;
    for(int i=0;i<R;++i){
      f>>X[i].a>>X[i].b>>Y[i].a>>Y[i].b;
      if(!f||!(X[i].a|X[i].b)||!(Y[i].a|Y[i].b))throw std::runtime_error("term");
      M.push_back(tens(X[i],Y[i],m,n));T t=nor(X[i]);
      auto [it,ok]=D.emplace(t,(int)S.size());if(ok){S.push_back(t);G.push_back({});}
      G[it->second].push_back(i);
    }
    U a=(U(1)<<m)-1,b=(U(1)<<n)-1;
    auto start=std::chrono::steady_clock::now();
    auto expired=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count()>=bound;};
    std::set<std::vector<int>> planes,found;
    uint64_t trip=0,cand=0;bool complete=true;
    const int L=(int)S.size();
    for(int i=0;i<L&&complete;++i)for(int j=i+1;j<L&&complete;++j){
      T x=S[i],y=S[j];T p=add(x,y,a),q=add(x,neg(y),a);
      T p0=nor(p),q0=nor(q);
      std::vector<int>I{i,j};
      for(auto u:{p0,q0})if(auto at=D.find(u);at!=D.end())I.push_back(at->second);
      for(int k=j+1;k<L;++k){
        if((++trip&8191)==0&&expired()){complete=false;break;}
        T z=S[k];if(z==p0||z==q0)continue;
        std::vector<int> rr=I;rr.push_back(k);
        for(T w:{x,y,p,q})for(T u:{add(w,z,a),add(w,neg(z),a)}){
          auto it=D.find(nor(u));if(it!=D.end())rr.push_back(it->second);
        }
        if(rr.size()<4)continue;
        std::sort(rr.begin(),rr.end());
        rr.erase(std::unique(rr.begin(),rr.end()),rr.end());
        if(!planes.insert(rr).second)continue;
        std::vector<std::pair<int,int>> group;
        for(int h:rr)for(int t:G[h])group.push_back({h,t});
        if((int)group.size()<target)continue;
        std::vector<int> pick,dirs;
        std::function<void(int)> search=[&](int v){
          if(!complete)return;
          if((int)pick.size()==target){
            std::vector<int>w=dirs;std::sort(w.begin(),w.end());w.erase(std::unique(w.begin(),w.end()),w.end());
            if(w.size()<4)return;
            if((++cand&8191)==0&&expired()){complete=false;return;}
            std::vector<T>bb;for(int u:pick)bb.push_back(Y[u]);
            if(rank(bb,b)>target-3)return;
            int lim=(m*n+63)/64;
            if(prod_rank(M,pick,lim)!=target-1)return;
            for(int i=0;i<target;++i){auto q=pick;q.erase(q.begin()+i);if(prod_rank(M,q,lim)!=target-1)return;}
            auto q=pick;std::sort(q.begin(),q.end());found.insert(q);return;
          }
          for(int u=v;u+(target-(int)pick.size())<=(int)group.size();++u){
              pick.push_back(group[u].second);dirs.push_back(group[u].first);search(u+1);pick.pop_back();dirs.pop_back();
          }
        };
        search(0);
        if(!complete)break;
      }
    }
    std::ofstream out(argv[2]);
    out<<R"({"complete":)"<<(complete?"true":"false")<<R"(,"triples":)"<<trip<<R"(,"planes":)"<<planes.size()<<R"(,"six_candidates":)"<<cand<<R"(,"supports":[)";
    bool first=true;for(auto&r:found){if(!first)out<<",";first=false;out<<"[";for(int i=0;i<target;++i)out<<(i?",":"")<<r[i];out<<"]";}out<<"]}\n";
    std::cout<<complete<<" "<<trip<<" "<<planes.size()<<" "<<cand<<" "<<found.size()<<"\n";
  }catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 1;}
}
