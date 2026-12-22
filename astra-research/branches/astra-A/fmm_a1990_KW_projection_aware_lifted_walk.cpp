#define main original_integral_main
#include "fmm_a115_native_integral_walk.cpp"
#undef main
#include <string>
bool alive(Term const&t){
 I B=t.a[1].z;bool ok=false;
 while(B){int i=__builtin_ctzll(B);B&=B-1;if(i%7){ok=true;break;}}
 if(!ok)return false;
 for(int j=1;j<7;j++)for(int i=0;i<6;i++)if(t.a[2].x[6*j+i]!=(j==3||j==4?t.a[2].x[i]:0))return true;
 return false;
}
int pcount(State const&S){int q=0;for(auto&t:S)q+=alive(t);return q;}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 const char* seedname=argv[1],*prefix=argv[2];
 int maxms=atoi(argv[3]);std::mt19937_64 g(std::stoull(argv[4]));
 auto pick=[&](int n){return int(g()%n);};
 int flips=0,plus=0,restarts=0,saved=0;
 State seed=load(seedname);if(N!=std::array<int,3>{6,6,7})return 3;
 bound=8;scalarcap=64;int best=pcount(seed),base=seed.size();
 auto now=std::chrono::steady_clock::now();auto time=[&](){return std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-now).count();};
 State S=seed;std::vector<State>pool={seed};std::unordered_set<I> H={key(seed)};
 std::cout<<"starting "<<base<<" projection "<<best<<std::endl;
 for(int steps=0;steps<5000000&&(steps%128||time()<maxms);steps++){
  int D0=pcount(S);
  if(steps%700==0||(D0>best+3&&steps%5==0)){S=pool[pick(pool.size())];D0=pcount(S);restarts++;}
  auto G=dict(S);std::vector<std::array<int,3>> bag;
  for(int h=0;h<3;h++)for(int i=0;i<(int)S.size();i++)for(int j=i+1;j<(int)S.size()&&G[h][i].first==G[h][j].first;j++){
   int u=G[h][i].second,v=G[h][j].second;if(equal(S[u].a[h],S[v].a[h])){bag.push_back({u,v,h});bag.push_back({v,u,h});}
  }
  std::array<int,3>I0{};Term A,B,C;int bestq=-100000,delta=0;bool move=false;
  int trials=pick(6)?9:1;
  for(int t=0;t<trials;t++){
   int i,j,h;bool addterm=(S.size()<size_t(base+3)&&(bag.empty()||pick(15)==0));
   if(addterm){i=pick(S.size());j=pick(S.size());h=pick(3);if(i==j||equal(S[i].a[h],S[j].a[h]))continue;}
   else{if(bag.empty())continue;auto q=bag[pick(bag.size())];i=q[0];j=q[1];h=q[2];}
   Term x=S[i],y=S[j],z;
   if(addterm){if(!do_plus(x,y,z,h,pick(2)?1:-1,pick(2)?1:-1))continue;}
   else {int q[6]={1,-1,1,-1,2,-2};int a=q[pick(6)],b=1;
         if(pick(7)==0){a=pick(2)?1:-1;b=2;}
         if(!valid_flip(x,y,h,a,b))continue;}
   int p=alive(x)+alive(y)+(addterm&&alive(z))-alive(S[i])-alive(S[j]);
   int sc=-30*p+5*common(G,x,S[i])+5*common(G,y,S[j])-
           (descr(x)+descr(y))/15-3*int(addterm);
   if(sc<=bestq)continue;
   bestq=sc;delta=addterm;move=true;A=x;B=y;C=z;I0={i,j,p};
  }
  if(!move)continue;
  if(I0[2]>0&&(D0>=best+3||pick(3)))continue;
  std::vector<int> touch{I0[0],I0[1]};
  S[I0[0]]=A;S[I0[1]]=B;
  if(delta){touch.push_back(S.size());S.push_back(C);plus++;}else flips++;
  consolidate(S,touch);
  int d=pcount(S),r=S.size();
  if(d<best){best=d;saved++;save(S,(std::string(prefix)+std::to_string(saved)+".txt").c_str());
             std::cout<<"actual rectangular "<<r<<" projected "<<best<<" at "<<steps<<" "<<time()<<std::endl;}
  if(d<=best+1&&H.insert(key(S)).second){
    if(pool.size()<100)pool.push_back(S);else if(!pick(5))pool[pick(pool.size())]=S;
    if(d==best&&saved<18&&pick(13500)==0){saved++;save(S,(std::string(prefix)+std::to_string(saved)+".txt").c_str());}
  }
  if(best<=152)break;
 }
 std::cout<<"finished width "<<best<<" flips "<<flips<<" plus "<<plus<<" archives "<<pool.size()<<" restarts "<<restarts<<" saved "<<saved<<std::endl;
}
