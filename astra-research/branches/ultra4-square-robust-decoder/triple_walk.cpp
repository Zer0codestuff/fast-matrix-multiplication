#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#include <unordered_set>
#include <string>
using namespace std;
using U=uint64_t;
struct Term{array<array<uint8_t,12>,3>F{};int w=1;};
using State=vector<Term>;
using Step=array<int,5>;
struct Node{State X;vector<Step> path;};
int p,inv[31];const int dim[]={8,12,12};
mt19937_64 ran;
int md(int x){x%=p;return x<0?x+p:x;}
bool canon(Term&x){
 for(int h=0;h<3;h++){
  auto &f=x.F[h];int i=0;while(i<dim[h]&&!f[i])i++;
  if(i==dim[h]||!x.w)return false;
  int r=f[i];x.w=md(x.w*r);
  for(int j=i;j<dim[h];j++)f[j]=md(f[j]*inv[r]);
 }
 return true;
}
void red(State&V){
 for(int i=0;i<int(V.size());)if(!canon(V[i]))V.erase(V.begin()+i);else i++;
 bool go=true;
 while(go){
  go=false;
  for(int i=0;i<int(V.size())&&!go;i++)for(int j=0;j<i&&!go;j++){
   int h=-1,k=0;for(int z=0;z<3;z++)if(V[i].F[z]==V[j].F[z])k++;else h=z;
   if(k<2)continue;
   if(h<0)V[j].w=md(V[i].w+V[j].w);
   else{for(int z=0;z<dim[h];z++)V[j].F[h][z]=md(V[i].w*V[i].F[h][z]+V[j].w*V[j].F[h][z]);V[j].w=1;}
   V.erase(V.begin()+i);if(!canon(V[j]))V.erase(V.begin()+j);
   go=true;
  }
 }
}
vector<array<int,3>> shared(State const&V){
 vector<array<int,3>>R;
 for(int i=0;i<int(V.size());i++)for(int j=0;j<i;j++)for(int a=0;a<3;a++)if(V[i].F[a]==V[j].F[a]){
    R.push_back({a,i,j});R.push_back({a,j,i});
 }
 return R;
}
bool change(State&V,Step st){
 auto [a,i,j,l,t]=st;
 if(i==j)return false;int b=(a+1)%3,c=(a+2)%3,k=i;
 if(l){
  if(V[i].F[a]==V[j].F[a])return false;
  Term E=V[i];E.F[a]=V[j].F[a];E.w=md(E.w*l);
  for(int q=0;q<dim[a];q++)V[i].F[a][q]=md(V[i].F[a][q]-l*V[j].F[a][q]);
  V.push_back(E);k=int(V.size())-1;
 }
 if(V[k].F[a]!=V[j].F[a])return false;
 for(int q=0;q<dim[b];q++)V[k].F[b][q]=md(V[k].w*V[k].F[b][q]+t*V[j].w*V[j].F[b][q]);
 V[k].w=1;
 for(int q=0;q<dim[c];q++)V[j].F[c][q]=md(V[j].F[c][q]-t*V[k].F[c][q]);
 red(V);return true;
}
U digest(State const&X){
 vector<U> A;
 for(auto&t:X){
  U h=0xebf9c9b9;for(auto&f:t.F)for(int v:f)h=(h^(v+31))*1099511628211ull;
  A.push_back((h^(t.w+7))*1099511628211ull);
 }
 sort(A.begin(),A.end());U h=0xc81edc9e;for(U x:A)h=(h^x)*1099511628211ull;return h;
}
int main(int argc,char**argv){
 assert(argc>=4);p=atoi(argv[1]);int count=atoi(argv[2]);ran.seed(stoull(argv[3]));int cap=argc>=5?atoi(argv[4]):23;
 for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(md(i*j)==1)inv[i]=j;
 int N;cin>>N; State seed(N);for(auto&t:seed)for(int a=0;a<3;a++)for(int i=0;i<dim[a];i++){int x;cin>>x;t.F[a][i]=md(x);}
 assert(cin);red(seed);assert(seed.size()==21);
 array<vector<Node>,25>B;B[21].push_back({seed,{}});
 unordered_set<U> seen;seen.insert(digest(seed));
 array<int,25> hits{};int dead=0;int best=21;
 for(int q=0;q<count;q++){
  int rr=21;unsigned z=ran()%100;
  if(z>=50)rr=22;if(z>=80)rr=23;
  if(rr>cap||B[rr].empty())rr=21;
  auto &old=B[rr][ran()%B[rr].size()];
  State V=old.X;vector<Step>E;
  int moves=1+(ran()%9);
  for(int k=0;k<moves;k++){
   auto D=shared(V);int n=int(V.size());int a,i,j,l=0,t=1+(ran()%(p-1));
   if(V.size()<cap&&(D.empty()||ran()%100<22)){
    i=ran()%n;j=ran()%n;a=ran()%3;l=1+(ran()%(p-1));
   }else if(!D.empty()){
    auto S=D[ran()%D.size()];a=S[0];i=S[1];j=S[2];
   }else break;
   Step st={a,i,j,l,t};
   if(!change(V,st))continue;
   E.push_back(st);
   if(V.size()<21)break;
  }
  if(E.empty())continue;
  if(!seen.insert(digest(V)).second)continue;
  int b=V.size();hits[b]++;
  vector<Step> H=old.path;H.insert(H.end(),E.begin(),E.end());
  if(b<best){
   cerr<<"DOWN "<<q<<" products "<<b<<" steps "<<H.size()<<"\n";
   cout<<p<<" "<<H.size()<<" "<<b<<"\n";for(auto x:H){for(int z:x)cout<<z<<" ";cout<<"\n";}
   for(auto&t:V){cout<<t.w<<" ";for(int a=0;a<3;a++)for(int k=0;k<dim[a];k++)cout<<int(t.F[a][k])<<" ";cout<<"\n";}
   return 0;
  }
  if(H.size()<120&&b<=cap){
   auto&S=B[b];Node J{V,H};if(S.size()<120)S.push_back(J);else S[1+ran()%(S.size()-1)]=J;
  }
  if(q%100000==0)cerr<<"progress "<<q<<" seen "<<seen.size()<<" pools "<<B[21].size()<<" "<<B[22].size()<<" "<<B[23].size()<<"\n";
 }
 cerr<<"done "<<count<<" seen "<<seen.size()<<" ranks "<<hits[21]<<" "<<hits[22]<<" "<<hits[23]<<"\n";
}
