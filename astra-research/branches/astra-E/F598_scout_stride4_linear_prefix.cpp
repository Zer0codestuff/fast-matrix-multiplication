#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned __int128; using K=array<U,3>;
struct Key{uint32_t a,b,c;bool operator==(const Key&o)const{return a==o.a&&b==o.b&&c==o.c;}};
struct Hash{size_t operator()(const Key& k)const{uint64_t t=k.a*0x9e3779b97f4a7c15ULL+k.b*0x94d049bb133111ebULL+k.c*0x253a0e61ce4be525ULL;t^=t>>30;t*=0xbf58476d1ce4e5b9ULL;return t^(t>>31);}};
struct Ans{double c;int i;};
using Term=array<int,3>;
static vector<vector<Term>> T;
static unordered_map<Key,Ans,Hash> C[3];
struct KH{size_t operator()(const K& k)const {
 uint64_t z=0;
 for(U x:k){z^=uint64_t(x)+0x9e3779b97f4a7c15ULL+(z<<6)+(z>>2);
             z^=uint64_t(x>>64)+0xbf58476d1ce4e5b9ULL+(z<<6)+(z>>2);}
 return z;
}};
static unordered_map<K,Ans,KH> C3;
static double W[8];
int flag(U x){return x==1;}
array<U,16> transitions(U k,int d){
 array<U,16> ret{};U quadrants[4]{};int h=1<<(d-1),n=h*2;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)
  quadrants[2*(i>=h)+(j>=h)]|=((k>>(2*(n*i+j)))&3)<<(2*(h*(i%h)+(j%h)));
 for(int i=1;i<16;i++){int j=__builtin_ctz((unsigned)i);ret[i]=ret[i&(i-1)]|quadrants[j];}
 return ret;
}
bool dead(K x){return !x[0]||!x[1]||!x[2];}
Ans solve(K x,int d){
 if(dead(x))return {0,-1};
 if(!d)return {W[4*flag(x[0])+2*flag(x[1])+flag(x[2])],-2};
 Key k{uint32_t(x[0]),uint32_t(x[1]),uint32_t(x[2])};
 if(d<3){auto r=C[d].find(k);if(r!=C[d].end())return r->second;}else{auto r=C3.find(x);if(r!=C3.end())return r->second;}
 auto a=transitions(x[0],d),b=transitions(x[1],d),c=transitions(x[2],d);
 Ans best{1e9,-1};
 for(int i=0;i<(int)T.size();i++){
    double tot=0;
    for(auto&row:T[i]){
       K y{a[row[0]],b[row[1]],c[row[2]]};
       if(!dead(y)){
          if(d==1)tot+=W[4*flag(y[0])+2*flag(y[1])+flag(y[2])];
          else tot+=solve(y,d-1).c;
          if(tot>best.c+1e-10)break;
       }
    }
    if(tot<best.c-1e-10)best={tot,i};
 }
 if(d<3)C[d].emplace(k,best);else C3.emplace(x,best);
 return best;
}
void print_tree(K x,int d,ostream& os){
 auto an=solve(x,d);
 if(an.i<0){os<<"null";return;}
 os<<"["<<an.i;
 if(d>1){
    auto a=transitions(x[0],d),b=transitions(x[1],d),c=transitions(x[2],d);
    for(auto&r:T[an.i]){
       os<<",";
       print_tree({a[r[0]],b[r[1]],c[r[2]]},d-1,os);
    }
 }
 os<<"]";
}
using Pm=array<int,16>;
using Outer=array<U,16>;
Outer orig(const Pm& P,const Pm& Q,int mark,int pre) {
    U blocks[4]{};
    for(int i=0;i<16;i++)for(int j=0;j<16;j++){
       int a=P[i],b=Q[j];bool prev=pre,ok=true;
       for(int d=3;d>=0;d--){
          bool hit=2*((a>>d)&1)+((b>>d)&1)==mark;
          if(prev&&hit){ok=false;break;}prev=hit;
       }
       if(ok)blocks[2*(i>=8)+(j>=8)]|=U(prev?1:2)<<(2*(8*(i%8)+j%8));
    }
    Outer v{};
    for(int i=1;i<16;i++){int j=__builtin_ctz((unsigned)i);v[i]=v[i&(i-1)]|blocks[j];}
    return v;
}
int main(int argc,char**argv){
 int q=argc>1?atoi(argv[1]):0,budget=argc>2?atoi(argv[2]):64;
 ifstream in("F592_TEMPLATE_INPUT.txt");int nt,no;in>>nt>>no;
 for(int i=0,x;i<no;i++)in>>x;
 T.resize(nt);for(auto&t:T){int k;in>>k;t.resize(k);for(auto&r:t)for(int &x:r)in>>x;}
 const double lambda=6.379030726988086, z=lambda*lambda, wa=18/(z-19);
 W[0]=1;W[1]=W[2]=W[4]=wa;W[3]=W[5]=W[6]=(12+14*wa)/z;W[7]=(8+6*wa)/z;
 vector<Pm> P;
 for(int k=0;k<64;k++){
    int r[4]={8,4,2,1},n=0;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){if(k>>n&1)r[i]|=1<<(3-j);n++;}
    Pm out{};for(int x=0;x<16;x++){int y=0;for(int i=0;i<4;i++)y|=__builtin_parity((unsigned)(x&r[i]))<<(3-i);out[x]=y;}
    P.push_back(out);
 }
 C[1].reserve(300000);C[2].reserve(300000);C3.reserve(300000);
 double best=1e300;int win=-1,action=-1;
 cout.precision(17);
 for(int t=0;t<budget&&t<64;t++) {
    int pp=t==0?63:t-1; // cumulative suffix XOR first
    auto a=orig(P[pp],P[pp],0,(q>>2)&1),b=orig(P[pp],P[pp],2,(q>>1)&1),c=orig(P[pp],P[pp],3,q&1);
    for(int i=0;i<nt;i++){
      double tot=0;
      for(auto&r:T[i]){tot+=solve({a[r[0]],b[r[1]],c[r[2]]},3).c;if(tot>best+1e-10)break;}
      if(tot<best-1e-10){best=tot;win=pp;action=i;
        cout<<"q "<<q<<" improved "<<best<<" perm "<<pp<<" action "<<action<<" threshold "<<pow(lambda,4)*W[q]<<endl;}
    }
 }
 auto a=orig(P[win],P[win],0,(q>>2)&1),b=orig(P[win],P[win],2,(q>>1)&1),c=orig(P[win],P[win],3,q&1);
 ofstream f("F598_STRIDE4_Q"+to_string(q)+"_COMMON.json");f.precision(17);
 auto field=[&](const char* l){f<<char(34)<<l<<char(34)<<":";};
 f<<"{";field("q");f<<q<<",";field("score");f<<best<<",";field("threshold");f<<pow(lambda,4)*W[q]<<",";
 field("perms");f<<"[";
 for(int v=0;v<3;v++){if(v)f<<",";f<<"[";for(int j=0;j<16;j++){if(j)f<<",";f<<P[win][j];}f<<"]";}
 f<<"],";field("tree");f<<"["<<action;
 for(auto&r:T[action]){f<<",";print_tree({a[r[0]],b[r[1]],c[r[2]]},3,f);}
 f<<"]}"<<endl;
 cout<<"q "<<q<<" caches "<<C[1].size()<<" "<<C[2].size()<<" "<<C3.size()<<" best "<<best<<" selected "<<win<<endl;
}
