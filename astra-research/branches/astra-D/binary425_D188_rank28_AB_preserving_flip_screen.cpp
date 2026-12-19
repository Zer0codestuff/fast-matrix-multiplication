#define D181_LIBRARY
#include "binary425_D181_rank28_physical_column_projection.cpp"
#include <fstream>
struct Lin {
 array<U,28> P{};
 void add(U u){
  while(u){int j=31-__builtin_clz(u);if(P[j])u^=P[j];else{P[j]=u;return;}}
 }
 U rem(U x)const{
   U y=0;
   while(x){int j=31-__builtin_clz(x);if(P[j])x^=P[j];else{y|=1u<<j;x^=1u<<j;}}
   return y;
 }
};
vector<pair<U,U>> planes(){
   vector<pair<U,U>> R;set<U>S;
   for(U x=1;x<16;x++)for(U y=x+1;y<16;y++){
      U s=(1u<<x)|(1u<<y)|(1u<<(x^y));
      if(S.insert(s).second)R.emplace_back(x,y);
   }
   assert(R.size()==35);return R;
}
int gate(const Alg&T,pair<U,U>&good){
 E A;vector<U>K;
 array<U,8>sigma{};array<U,16>omega{};
 for(int j=0;j<28;j++){
    V p=dy(T[j][0],T[j][1],8);B r=0;
    if(A.solve(p,r))K.push_back((1u<<j)^U(r));
    else A.add(p,1ull<<j);
    for(U t=T[j][0];t;t&=t-1)sigma[low(t)]|=1u<<j;
    for(U t=T[j][2];t;t&=t-1)omega[low(t)]|=1u<<j;
 }
 if(K.size()<2)return -1;
 assert(K.size()==2);K.push_back(K[0]^K[1]);
 array<array<U,2>,16>gamma{};
 for(U p=1;p<16;p++)for(U x=p;x;x&=x-1){int s=low(x);gamma[p][0]^=sigma[2*s];gamma[p][1]^=sigma[2*s+1];}
 static const auto R=planes();int best=0;
 for(auto [p,q]:R){
    array<U,4>u{gamma[p][0],gamma[p][1],gamma[q][0],gamma[q][1]};
    Lin base;
    for(U a:u)for(U b:omega)base.add(a&b);
    array<array<U,4>,3>M;
    for(int k=0;k<3;k++)for(int j=0;j<4;j++)M[k][j]=base.rem(K[k]&u[j]);
    for(int k=0;k<3;k++)for(int l=0;l<3;l++)if(k!=l){
       array<U,28>Q{};int bad=0;
       for(int t=0;t<8;t++){
          U x=t<4?M[k][t]:M[l][t-4];
          U c=(t==0||t==6)?1:(t==1||t==7)?2:0;
          while(x){int i=31-__builtin_clz(x);if(Q[i]){U y=Q[i];x^=y&((1u<<28)-1);c^=y>>28;}else{Q[i]=x+(c<<28);break;}}
          if(!x)bad|=c;
          if(bad==3)break;
       }
       if(!bad){good={p,q};return 2;}
       best=max(best,bad==3?0:1);
    }
 }
 return best;
}
vector<Alg> read(string p){
 ifstream f(p);string l;vector<Alg>Y;
 while(getline(f,l))if(l.starts_with("CHART ")){
   Alg T(28);for(auto&t:T)f>>t[0]>>t[1]>>t[2];Y.push_back(T);
 }
 return Y;
}
int main(int argc,char**argv){
 vector<Alg>Q;set<Alg>seen;
 for(int k=1;k<=2;k++)for(auto t:read(argv[k]))if(seen.insert(t).second)Q.push_back(t);
 int lo=stoi(argv[3]),hi=stoi(argv[4]),steps=stoi(argv[5]);mt19937 rnd(stoi(argv[6]));
 uint64_t gate_count=0;map<int,int>C;int passed=0;
 for(int i=lo;i<min(hi,int(Q.size()));i++){
    Alg X=Q[i],best=X;int point=-1;unordered_set<B> seen;
    for(int t=0;t<steps;t++){
       if(X.size()!=28||t%128==127)X=best;
       if(seen.insert(scheme_hash(X)).second){
          assert(X.size()==28);
          pair<U,U>h;int score=gate(X,h);++gate_count;C[score]++;
          if(score>point){point=score;best=X;}
          if(score==2){++passed;assert(exact28(X));cout<<"CHART "<<i<<' '<<t<<" 28"<<endl;for(T t:X)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';}
       }
       vector<array<int,3>>M;
       auto on=[&](){moves(X,M);M.erase(remove_if(M.begin(),M.end(),[](auto J){return J[2]==2;}),M.end());};
       on();if(M.empty()){X=Q[i];on();if(M.empty())break;}
       auto J=M[rnd()%M.size()];
       if(J[2]==0&&M.size()>1&&(rnd()&1)){J=M[rnd()%M.size()];}
       flip(X,J,rnd()&1);
    }
    cout<<"clock "<<i<<" best "<<point<<" seen "<<seen.size()<<" gate_count "<<gate_count<<" passed "<<passed<<endl;
 }
 cout<<"SUMMARY "<<gate_count<<" passed "<<passed<<endl;
 for(auto [a,b]:C)cout<<a<<' '<<b<<endl;
}
