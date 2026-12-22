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
 if(d<3){auto r=C[d].find(k);if(r!=C[d].end())return r->second;}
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
 if(d<3)C[d].emplace(k,best);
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
int lin(int i,int r,int s){return 4*__builtin_parity((unsigned)(i&r))+2*__builtin_parity((unsigned)(i&s))+(i&1);}
int main(int argc,char**argv){
 int q=argc>1?atoi(argv[1]):0,mode=argc>2?atoi(argv[2]):0;
 ifstream in("F592_TEMPLATE_INPUT.txt");int nt,no;in>>nt>>no;
 for(int i=0,x;i<no;i++)in>>x;
 T.resize(nt);for(auto&t:T){int k;in>>k;t.resize(k);for(auto&r:t)for(int &x:r)in>>x;}
 const double rho=(45+sqrt(1345.))/2, v=(rho-26)/18;W[0]=1;W[1]=W[2]=W[4]=v;W[3]=W[5]=W[6]=(12+14*v)/rho;W[7]=(8+6*v)/rho;
 vector<array<int,8>> P;
 for(int r=1;r<8;r++)for(int s=1;s<8;s++){
    array<int,8> f{};int seen=0;for(int i=0;i<8;i++){f[i]=lin(i,r,s);seen|=1<<f[i];}
    if(seen==255)P.push_back(f);
 }
 int n=P.size(),mark[3]={0,2,3};
 vector<U> L(3*n*n);
 auto off=[&](int g,int x,int y){return (g*n+x)*n+y;};
 for(int g=0;g<3;g++)for(int x=0;x<n;x++)for(int y=0;y<n;y++){
    U t=0;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){
       int a=P[x][i],b=P[y][j];bool prev=(q>>(2-g))&1, ok=true;
       for(int d=2;d>=0;d--){
          bool hit=2*((a>>d)&1)+((b>>d)&1)==mark[g];
          if(prev&&hit){ok=false;break;}prev=hit;
       }
       if(ok)t|=U(prev?1:2)<<(2*(8*i+j));
    }
    L[off(g,x,y)]=t;
 }
 C[1].reserve(300000);C[2].reserve(300000);
 double best=1e9;int cnt=0,ix=-1,iy=-1,iz=-1;K bk{};
 cout.precision(16);
 for(int x=0;x<n;x++)for(int y=0;y<n;y++)for(int z=0;z<n;z++){
   if(mode==0&&!(x==y&&y==z))continue;
   if(mode==1&&!(x==y||y==z||x==z))continue;
   K k{L[off(0,x,y)],L[off(1,y,z)],L[off(2,z,x)]};
   auto a=solve(k,3);
   if(a.c<best-1e-10){best=a.c;ix=x;iy=y;iz=z;bk=k;cout<<"q "<<q<<" improved "<<best<<" perm "<<x<<" "<<y<<" "<<z<<" threshold "<<pow(rho,1.5)*W[q]<<endl;}
   cnt++;
 }
 ofstream f("F594_STRIDE3_Q"+to_string(q)+"_MODE"+to_string(mode)+".json");
 f.precision(17);
 f<<"{"<<char(34)<<"q"<<char(34)<<":"<<q<<","<<char(34)<<"mode"<<char(34)<<":"<<mode<<","<<char(34)<<"score"<<char(34)<<":"<<best<<","<<char(34)<<"threshold"<<char(34)<<":"<<pow(rho,1.5)*W[q]<<","<<char(34)<<"perms"<<char(34)<<":[";
 for(int a=0;a<3;a++){if(a)f<<",";f<<"[";int i= a==0?ix:a==1?iy:iz;for(int j=0;j<8;j++){if(j)f<<",";f<<P.at(i)[j];}f<<"]";}
 f<<"],"<<char(34)<<"tree"<<char(34)<<":";print_tree(bk,3,f);f<<"}"<<endl;
 cout<<"q "<<q<<" count "<<cnt<<" caches "<<C[1].size()<<" "<<C[2].size()<<" best "<<best<<" index "<<ix<<" "<<iy<<" "<<iz<<endl;
}
