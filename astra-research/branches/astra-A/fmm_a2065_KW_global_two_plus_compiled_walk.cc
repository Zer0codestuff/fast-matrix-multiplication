#define main primitive_plus_main
#include "fmm_a16_plus_gf2.cpp"
#undef main
#include <random>
#include <unordered_set>
#include <cassert>
struct XX{
 std::array< U,21>v{};
 int top()const{for(int j=20;j>=0;j--)if(v[j])return 64*j+63-__builtin_clzll(v[j]);return -1;}
 void xors(const XX&b,int upto){for(int i=0;i<=upto;i++)v[i]^=b.v[i];}
};
struct Mask{std::array<U,3>v{};
 void set(int j){v[j>>6]|=1ULL<<(j&63);}
 void xors(Mask b){for(int i=0;i<3;i++)v[i]^=b.v[i];}
};
XX dy(U a,U b){
 XX z;
 for(;a;a&=a-1){
  int i=36*__builtin_ctzll(a),w=i&63;z.v[i>>6]|=b<<w;
  if(w+36>64)z.v[(i>>6)+1]|=b>>(64-w);
 }return z;
}
S comp(const S&s,int h){
 int a=(h+1)%3,b=(h+2)%3;
 std::array<XX,1296> P; std::array<Mask,1296>C;std::array<char,1296> have{};
 S T;T.reserve(s.size());
 for(auto u:s){
  XX x=dy(u[a],u[b]);Mask z;bool keep=false;
  for(int j=x.top();j>=0;j=x.top()){
   if(!have[j]){P[j]=x;z.set(T.size());C[j]=z;have[j]=1;T.push_back(u);keep=true;break;}
   x.xors(P[j],j>>6);z.xors(C[j]);
  }
  if(!keep)for(int w=0;w<3;w++)for(U q=z.v[w];q;q&=q-1)T[64*w+__builtin_ctzll(q)][h]^=u[h];
 }
 T.erase(std::remove_if(T.begin(),T.end(),[](auto&x){return !nz(x);}),T.end());
 return T;
}
void full(S&s){
 while(true){
  S t=s;
  for(int h=0;h<3;h++){S z=comp(s,h);if(z.size()<t.size())t=std::move(z);}
  if(t.size()==s.size())break;
  s=std::move(t);
 }
}
U sig(S s){
 std::sort(s.begin(),s.end());
 U h=0x44f70b1cf71ea773ULL;
 for(auto a:s)for(U x:a){h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);h=(h<<17)|(h>>47);}
 return h;
}
int main(int argc,char**argv){
 if(argc!=6)return 2;
 int ms=atoi(argv[3]),seed=atoi(argv[4]),extra=atoi(argv[5]);std::mt19937_64 g(seed);
 std::ifstream f(argv[1]);int J;f>>J;std::vector<S>D(J);
 for(auto &t:D){int n;f>>n;t.resize(n);for(auto &z:t)f>>z[0]>>z[1]>>z[2];}
 if(!f)return 3;
 auto stamp=Clock::now();
 auto elapsed=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now()-stamp).count();};
 int best=156;int saved=0;uint64_t nodes=0,steps=0,checks=0,returns=0;
 std::vector<std::pair<S,int>>pool;std::unordered_set<U>seen;
 auto save=[&](S &x,int parent){
  if(x.size()>static_cast<size_t>(best)||!seen.insert(sig(x)).second)return;
  ++returns;
  if(x.size()<static_cast<size_t>(best)||x.size()<=153){
   if(!verify(x,6,6,6))throw std::runtime_error("Brent failed");
   best=x.size();
   if(saved<80||x.size()<153){
    std::string p=std::string(argv[2])+"-"+std::to_string(saved++)+"-r"+std::to_string(best)+".txt";
    std::ofstream out(p);out<<"6 6 6 "<<best<<"\n";for(T t:x)out<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
    std::cout<<"certified "<<best<<" from "<<parent<<" "<<p<<" at "<<nodes<<" "<<steps<<"\n"<<std::flush;
   }
  }
  if(x.size()<=154){
   if(pool.size()<100)pool.emplace_back(x,parent);
   else if(g()%4==0)pool[g()%pool.size()]={x,parent};
  }
 };
 for(int i=0;i<J&&best>152;i++){
  S s=reduced(D[i],false);full(s);save(s,i);
 }
 for(int rep=0;elapsed()<ms&&best>152;rep++){
  int parent=(rep<J?rep:g()%J);
  S s=D[parent];
  if(rep>=J&&!pool.empty()&&g()%3){auto u=pool[g()%pool.size()];s=u.first;parent=u.second;}
  int cap=155+extra;
  for(int step=0;step<150&&best>152;step++){
   ++steps;
   std::vector<std::array<int,3>> bag;
   for(int h=0;h<3;h++){
    std::unordered_map<U,std::vector<int>> M;
    for(int i=0;i<(int)s.size();i++)M[s[i][h]].push_back(i);
    for(auto &[x,V]:M)for(int i:V)for(int j:V)if(i!=j)bag.push_back({h,i,j});
   }
   if(bag.empty())break;
   bool grow=extra&&g()%49==0&&s.size()<static_cast<size_t>(cap);
   S t=s;int h=0;
   if(grow){
    h=g()%3;int i=g()%s.size(),j=g()%s.size();
    if(i==j||s[i][h]==s[j][h])continue;
    T w=s[i];w[h]=s[j][h];t[i][h]^=s[j][h];t.push_back(w);flip(t,h,t.size()-1,j);
   }else{
    auto u=bag[g()%bag.size()];h=u[0];flip(t,h,u[1],u[2]);
   }
   ++nodes;
   size_t n=t.size();t=reduced(std::move(t),g()%2);
   if(t.size()<n){full(t);checks+=3;}
   else if((g()%5)==0){
    S q=comp(t,h);++checks;
    if(q.size()<t.size()){t=std::move(q);full(t);checks+=3;}
   }
   if(t.size()<=static_cast<size_t>(best))save(t,parent);
   if(t.size()<=s.size()||grow||g()%18==0)s=std::move(t);
   if((step&15)==0&&elapsed()>=ms)break;
  }
 }
 std::cout<<"finished best "<<best<<" seeds "<<J<<" nodes "<<nodes<<" steps "<<steps<<" checks "<<checks<<" distinct "<<returns<<" pool "<<pool.size()<<" elapsed "<<elapsed()<<'\n';
}
