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

std::array<std::unordered_map<U,int>,3> Parent;
int mixed(const T&t){
 int q=-1;
 for(int h=0;h<3;h++){
  auto z=Parent[h].find(t[h]);
  if(z==Parent[h].end())return 1;
  if(q<0)q=z->second;else if(q!=z->second)return 1;
 }
 return 0;
}
int mixed(const S&s){int r=0;for(auto t:s)r+=mixed(t);return r;}
int main(int argc,char**argv){
 if(argc!=7)return 2;
 int ms=atoi(argv[3]),seed=atoi(argv[4]),extra=atoi(argv[5]);std::mt19937_64 g(seed);
 std::ifstream pp(argv[6]);
 for(int h=0;h<3;h++){
  int n;pp>>n;for(int j=0;j<n;j++){U w;int k;pp>>w>>k;assert(!Parent[h].count(w));Parent[h][w]=k;}
 }
 std::ifstream f(argv[1]);int J;f>>J;std::vector<S>D(J);
 for(auto &t:D){int n;f>>n;t.resize(n);for(auto &z:t)f>>z[0]>>z[1]>>z[2];}
 if(!f)return 3;
 auto stamp=Clock::now();
 auto elapsed=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now()-stamp).count();};
 int best=156;int saved=0;uint64_t nodes=0,steps=0,checks=0,returns=0,pure=0;
 std::vector<std::tuple<S,int,int>>pool;std::unordered_set<U>seen;
 std::array<int,4> MX{};
 auto save=[&](S &x,int parent){
  int w=x.size(),m=mixed(x);
  if(w>155)return;
  if(w==153&&!m){++pure;return;}
  if(!seen.insert(sig(x)).second)return;
  ++returns;
  if(w<153||m>MX[w-152]){
   if(!verify(x,6,6,6))throw std::runtime_error("Brent failed");
   MX[w-152]=m;best=std::min(best,w);
   std::string p=std::string(argv[2])+"-"+std::to_string(saved++)+"-r"+std::to_string(w)+"-mixed"+std::to_string(m)+".txt";
   std::ofstream out(p);out<<"6 6 6 "<<w<<"\n";for(T t:x)out<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
   std::cout<<"certified "<<w<<" mixed "<<m<<" from "<<parent<<" "<<p<<" at "<<nodes<<" "<<steps<<"\n"<<std::flush;
  }
  if(m){
   if(pool.size()<220)pool.emplace_back(x,parent,m);
   else{
    int j=g()%pool.size();
    auto &[z,p,old]=pool[j];
    // Preserve return-to-width candidates and high mixing; never archive
    // a 153 state wholly internal to the old packets.
    if(g()%5==0||m>old+4*(w-int(z.size()))){z=x;p=parent;old=m;}
   }
  }
 };
 for(int i=0;i<J&&best>152;i++){
  S s=reduced(D[i],false);full(s);save(s,i);
 }
 for(int rep=0;elapsed()<ms&&best>152;rep++){
  int parent=(rep<J?rep:g()%J);
  S s=D[parent];
  if(rep>=J&&!pool.empty()&&g()%5){auto u=pool[g()%pool.size()];s=std::get<0>(u);parent=std::get<1>(u);}
  for(int step=0;step<180&&best>152;step++){
   ++steps;
   if(s.size()==153&&!mixed(s))break;
   std::vector<std::array<int,3>> bag;
   for(int h=0;h<3;h++){
    std::unordered_map<U,std::vector<int>> M;
    for(int i=0;i<(int)s.size();i++)M[s[i][h]].push_back(i);
    for(auto &[x,V]:M)for(int i:V)for(int j:V)if(i!=j)bag.push_back({h,i,j});
   }
   if(bag.empty())break;
   bool grow=extra&&g()%31==0&&s.size()<155;
   S t=s;int h=0;
   if(grow){
    h=g()%3;int i=g()%s.size(),j=g()%s.size();
    if(i==j||s[i][h]==s[j][h]||(!mixed(s[i])&&!mixed(s[j])))continue;
    T w=s[i];w[h]=s[j][h];t[i][h]^=s[j][h];t.push_back(w);flip(t,h,t.size()-1,j);
   }else{
    auto u=bag[g()%bag.size()];int value=-100;std::array<int,3> chosen=u;
    int tests=(g()%5)?7:1;
    for(int k=0;k<tests;k++){
     auto p0=k?bag[g()%bag.size()]:u;
     int d=p0[0],i=p0[1],j=p0[2],a=(d+1)%3,b=(d+2)%3;
     T x=s[i],y=s[j];x[a]^=y[a];y[b]^=x[b];
     int sc=4*(mixed(x)+mixed(y)-mixed(s[i])-mixed(s[j]))+(g()%5);
     if(sc>value){chosen=p0;value=sc;}
    }
    h=chosen[0];flip(t,h,chosen[1],chosen[2]);
   }
   ++nodes;
   size_t n=t.size();t=reduced(std::move(t),g()%2);
   if(t.size()<n){full(t);checks+=3;}
   else if((g()%5)==0){
    S q=comp(t,h);++checks;
    if(q.size()<t.size()){t=std::move(q);full(t);checks+=3;}
   }
   if(t.size()==153&&!mixed(t)){++pure;break;}
   if(t.size()<=155&&((step%4)==0||t.size()<=154))save(t,parent);
   if(t.size()<=s.size()||grow||g()%18==0)s=std::move(t);
   if((step&15)==0&&elapsed()>=ms)break;
  }
 }
 std::cout<<"finished best "<<best<<" seeds "<<J<<" nodes "<<nodes<<" steps "<<steps<<" checks "<<checks<<" distinct "<<returns<<" pure returned "<<pure<<" pool "<<pool.size()<<" elapsed "<<elapsed()<<"\n";
 for(int i=0;i<4;i++)std::cout<<"max mixed "<<152+i<<" "<<MX[i]<<"\n";
}
