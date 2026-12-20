#define main d529_main
#include "binary425_D529_width3_trace_graph.cpp"
#undef main
#include <map>
#include <set>
#include <regex>
#include <string>
using W=uint64_t;
U au[4]={1,2,4,7};
struct E20{array<U,20>P{};int r=0;void ins(U a){while(a){int j=31-__builtin_clz(a);if(P[j])a^=P[j];else{P[j]=a;++r;return;}}}U rem(U a)const{for(int j=19;j>=0;j--)if(a>>j&1)a^=P[j];return a;}};
U dy(U a,U b){U z=0;for(int j=0;j<4;j++)if(a>>j&1)z|=b<<(5*j);return z;}
U pi(U t){U z=0;for(int i=0;i<4;i++){z|=((t>>(5*i+3))&1)<<i;z|=((t>>(5*i+4))&1)<<(4+i);}return z;}
array<U,8> rref(array<U,8>R){for(int j=0;j<8;j++)if(R[j])for(int i=j+1;i<8;i++)if(R[i]>>j&1)R[i]^=R[j];return R;}
U lift(const array<U,8>&X,U y){U z=0;for(;y;y&=y-1)z^=X[__builtin_ctz(y)];return z;}
W key(U a,U b){return W(a)|(W(b)<<20);}

struct St534{uint64_t charts=0,low=0,wrong=0,bad=0,geom=0,full=0;};
void test(const AT&H,const array<Vec,4>&V,const E20&L,const E20&LT,const vector<array<U,2>>&C,St534&S){
  ++S.low;U t=0;for(auto [a,b]:C)if((t=L.rem(dy(a,b))))break;assert(t);
  map<W,U>M; 
  for(auto [a,b]:C){const U u=L.rem(dy(a,b));if(!u)continue;assert(u==t);
    for(U c=1;c<32;c++)if(c!=b){U x=L.rem(dy(a,c)),y=x^t;W k=key(x,y);M[k]|=1;}
    for(U c=1;c<16;c++)if(c!=a){U x=L.rem(dy(c,b)),y=x^t;W k=key(x,y);M[k]|=2;}
  }
  map<W,vector<array<U,3>>>HM;
  for(U i=0;i<4;i++)for(U q=1;q<=3;q++)for(U e:{0u,1u})for(U f:{0u,1u}){
    U a=H[q][i]^(e?au[i]:0), b=(q<<3)^V[q][i]^(f?v[i]:0);
    U x=L.rem(dy(a,b)),y=L.rem(dy(a^au[i],b^v[i]));
    if(x^y && (x^y)!=t)continue;
    HM[key(x,y)].push_back({i,q,dy(a,v[i])});
  }
  for(const auto &[k,f]:M){++S.wrong;if(f!=3)continue;++S.bad;
    array<U,4>J{};E20 Y=LT;
    for(W d:array<W,2>{0,k}){auto it=HM.find(d);if(it==HM.end())continue;
      for(auto x:it->second){J[x[0]]|=1u<<x[1];Y.ins(x[2]);}
    }
    bool ok=true;for(U j:J)if(__builtin_popcount(j)<2)ok=false;
    if(!ok)continue;++S.geom;
    if(Y.r<20)continue;++S.full;
    if(S.full<=25)cout<<"MIXED CHART "<<S.charts<<" low "<<S.low<<" K "<<k<<" Q "<<J[0]<<' '<<J[1]<<' '<<J[2]<<' '<<J[3]<<endl;
  }
}
void chart(const AT&H,const array<Vec,4>&V,bool dependent,const array<U,2>&Tail,St534&S){
  ++S.charts;E20 LT;array<U,8>X{};vector<array<U,2>>C;
  for(U i=0;i<4;i++)LT.ins(dy(au[i],v[i]));
  for(U i=0;i<(dependent?3:4);i++)for(U s=0;s<2;s++){
    U q=1u<<s;U u=dy(au[i],(q<<3)^V[q][i])^dy(H[q][i],v[i]);assert(pi(u)==1u<<(i+4*s));X[i+4*s]=u;LT.ins(u);
  }
  if(dependent)for(U s=0;s<2;s++){U u=dy(8,1u<<(s+3))^Tail[s];assert(pi(u)==1u<<(3+4*s));X[3+4*s]=u;LT.ins(u);}
  assert(LT.r==12);E P;set<U>D;
  for(U a=1;a<16;a++)for(U b=1;b<32;b++)if(!LT.rem(dy(a,b))){
    C.push_back({a,b});U t=pi(dy(a,b));if(t){D.insert(t);P.ins(t);}
  }assert(P.r==8);
  set<array<U,8>>current,next;current.insert(array<U,8>{});
  for(int k=0;k<7;k++){
    next.clear();
    for(auto R:current)for(U p:D){E U0;U0.P=R;U0.r=k;U0.ins(p);if(U0.r==k+1)next.insert(rref(U0.P));}
    current.swap(next);
  }
  cout<<"GRAPH "<<S.charts<<" dependent "<<dependent<<" rankone "<<C.size()<<" radical "<<D.size()<<" old "<<current.size()<<endl;
  for(const auto&R:current){E20 L;for(U i=0;i<4;i++)L.ins(dy(au[i],v[i]));for(U p:R)if(p)L.ins(lift(X,p));
    assert(L.r==11);test(H,V,L,LT,C,S);}
}
int main(){
 setup();St534 S;string line;regex get("[0-9]+");
 while(getline(cin,line)){
  bool dep=line.starts_with("CIRCUIT alpha ");
  if(!dep&&!line.starts_with("WITNESS alpha "))continue;
  vector<U>Z;for(sregex_iterator i(line.begin(),line.end(),get),j;i!=j;i++)Z.push_back(stoul(i->str()));
  assert(Z.size()==(dep?15:13));AT H{};array<Vec,4>V{};
  for(U i=0;i<4;i++){H[1][i]=Z[2*i];H[2][i]=Z[2*i+1];H[3][i]=H[1][i]^H[2][i];}
  V[1]=B[Z[8]];V[2]=B[Z[9]];V[3]=B[Z[8]^Z[9]];au[3]=dep?7:8;
  chart(H,V,dep,dep?array<U,2>{Z[10],Z[11]}:array<U,2>{0,0},S);
 }
 cout<<"SUMMARY charts "<<S.charts<<" low "<<S.low<<" K "<<S.wrong<<" bad "<<S.bad<<" geom "<<S.geom<<" surviving "<<S.full<<endl;
}
