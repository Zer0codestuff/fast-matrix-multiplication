#include <array>
#include <vector>
#include <algorithm>
#include <cmath>
#include <random>
#include <iostream>
#include <cstdlib>
using namespace std;
struct State { array<int,132> a; };
int pb[8]={2,4,2,4,-1,1,0,2},pc[4]={0,-2,0,-2},invs[5]={0,1,3,2,4};
vector<int> rr[3]; vector<array<int,32>> tar[3];
void init(){
 int D[3]={-1,0,2};int w[4]={2,2,-1,0};
 for(int h=0;h<3;h++){
  for(int r=0;r<32;r++)if(pb[r/4]+pc[r%4]<=D[h])rr[h].push_back(r);
  for(int k=0;k<4;k++)for(int i=0;i<2;i++)if(!(i==0&&k==0)&&w[k]==D[h]){
   array<int,32> a{}; for(int j=0;j<2;j++)a[(2*k+j)*4+(2*i+j)]=1;tar[h].push_back(a);
  }
 }
}
array<int,3> eval(const State &s){
 int prod[11][32];
 for(int t=0;t<11;t++)for(int b=0;b<8;b++)for(int c=0;c<4;c++)
    prod[t][4*b+c]=s.a[12*t+b]*s.a[12*t+8+c]%5;
 array<int,3> miss{};
 for(int h=0;h<3;h++){
  int B[32][32]{}; bool seen[32]={};auto &r=rr[h];int n=r.size();
  for(int t=0;t<11+(int)tar[h].size();t++){
   int a[32];
   for(int l=0;l<n;l++)a[l]=t<11?prod[t][r[l]]:tar[h][t-11][r[l]];
   for(int l=0;l<n;l++)if(a[l]){
     int v=a[l];
     if(!seen[l]){
       seen[l]=1;if(t>=11)miss[h]++;
       int iv=invs[v];for(int c=l;c<n;c++)B[l][c]=a[c]*iv%5;
       break;
     }
     for(int c=l;c<n;c++)a[c]=(a[c]+25-v*B[l][c])%5;
   }
  }
 }
 return miss;
}
int parts(array<int,3>a,int st){int x=a[0]+a[1]+a[2];if(st%3==0)return x*3+2*a[0];if(st%3==1)return x*3+2*a[2];return x;}
int main(int argc,char**argv){
 init();long long steps=argc>1?atoll(argv[1]):1000000;int sid=argc>2?atoi(argv[2]):1079;
 mt19937 gen(sid);uniform_real_distribution<double> U(0,1);
 State base,best;
 for(int &v:base.a)cin>>v;
 array<int,132> sup;for(int &v:sup)cin>>v;
 vector<int> lit,lost,all;
 for(int i=0;i<132;i++){all.push_back(i);if(sup[i])lit.push_back(i);if(sup[i]&&!base.a[i])lost.push_back(i);}
 best=base;auto bm=eval(best);int bw=bm[0]+bm[1]+bm[2];
 cerr<<"baseline "<<bm[0]<<" "<<bm[1]<<" "<<bm[2]<<endl;
 const long long period=6000;array<int,3> cm=bm;State cur=base;int st=0;
 vector<State> elite{base};
 auto keep=[&](const State &z, array<int,3> d,long long it){
   int v=d[0]+d[1]+d[2];
   if(v<bw){bw=v;bm=d;best=z;cerr<<"improved "<<it<<" "<<d[0]<<" "<<d[1]<<" "<<d[2]<<endl;}
   if(v<=bw+1&&gen()%23==0){
      if(elite.size()>=256)elite[gen()%256]=z;
      else elite.push_back(z);
   }
   if(v==0){
      cout<<"FOUND "<<sid<<" "<<it<<"\n";
      for(int i=0;i<132;i++)cout<<z.a[i]<<((i%12==11)?'\n':' ');
      exit(0);
   }
 };
 for(long long it=0;it<steps;it++){
   int at=it%period;
   if(at==0){
     st=gen()%12;
     cur=(gen()%4==0)?base:(gen()%5==0?best:elite[gen()%elite.size()]);
     cm=eval(cur);
   }
   State next=cur;
   int t=gen()%11, i=gen()%12;
   int mode=gen()%10;
   if(st<3){const auto &ls=(mode<=4&&!lost.empty())?lost:lit;int b=ls[gen()%ls.size()];next.a[b]=(next.a[b]+1+gen()%4)%5;}
   else if(st<7){const auto &ls=mode<=6?lit:all;int b=ls[gen()%ls.size()];next.a[b]=(next.a[b]+1+gen()%4)%5;}
   else if(mode<=7){next.a[12*t+i]=(next.a[12*t+i]+1+gen()%4)%5;}
   else {for(int j=0;j<12;j++)if(gen()%3==0)next.a[12*t+j]=(next.a[12*t+j]+1+gen()%4)%5;}
   auto dd=eval(next);int dif=parts(dd,st)-parts(cm,st);
   double temp=(st%3==2 ? 0.44 : 1.65)*(1-double(at)/period);
   if(dif<=0||U(gen)<exp(-dif/temp)){
      cur=next;cm=dd;keep(cur,cm,it);
   }
 }
 cout<<"NONE "<<sid<<" "<<steps<<" "<<bm[0]<<" "<<bm[1]<<" "<<bm[2]<<"\n";
 for(int i=0;i<132;i++)cout<<best.a[i]<<((i%12==11)?'\n':' ');
}
