"""A2076: compile a search that refuses rank-153 returns to the proved
isolated packet region, and rewards persistent physical bridges."""
from pathlib import Path
src=Path('fmm_a2065_KW_global_two_plus_compiled_walk.cc').read_text()
a=src.index('int main(int argc,char**argv)')
x=r'''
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
'''
Path('fmm_a2076_KW_persistent_global_bridge.cc').open('x').write(src[:a]+x)
