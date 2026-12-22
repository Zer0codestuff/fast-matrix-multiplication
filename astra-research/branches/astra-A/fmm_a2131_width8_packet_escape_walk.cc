#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <unordered_set>
#include <unordered_map>
#include <vector>
using namespace std;using U=uint64_t;using T=array<U,3>;using S=vector<T>;
#define LSB(X) __builtin_ctzll(X)
U BP(U x){U t=0;for(int i=0;i<6;i++)t|=((x>>(8*i))&63)<<(6*i);return t;}
T P(T t){return {t[0],BP(t[1]),t[2]&((1ULL<<36)-1)};}
bool nonzero(T t){return t[0]&&t[1]&&t[2];}
bool alive(T t){return nonzero(P(t));}
struct Task{S init;vector<T> base;int bw,parentcap;int classid;};
array<unordered_map<U,int>,3> pack;
bool crossed(T p){
 if(!nonzero(p))return false;
 int g=-1;for(int h=0;h<3;h++){auto q=pack[h].find(p[h]);if(q==pack[h].end())return true;if(g<0)g=q->second;else if(g!=q->second)return true;}
 return false;
}
int bridge(T t){return ((t[1]&0xc0c0c0c0c0c0ULL)||(t[2]>>36)) && alive(t);}
bool novel(T p,Task &q){return crossed(p);}
using Pivot=array<int,3>;
void flip(S&s,int i,int j,int h,int z){int a=(h+1+z)%3,b=(h+2-z)%3;s[i][a]^=s[j][a];s[j][b]^=s[i][b];}
void reduce(S&s){
 s.erase(remove_if(s.begin(),s.end(),[](T t){return !nonzero(t);}),s.end());
 bool again=true;
 while(again){again=false;for(int h=0;h<3&&!again;h++){
  int a=(h+1)%3,b=(h+2)%3;vector<int>I(s.size());for(int i=0;i<(int)s.size();i++)I[i]=i;
  sort(I.begin(),I.end(),[&](int i,int j){if(s[i][a]!=s[j][a])return s[i][a]<s[j][a];return s[i][b]<s[j][b];});
  for(int z=1;z<(int)I.size();z++)if(s[I[z]][a]==s[I[z-1]][a]&&s[I[z]][b]==s[I[z-1]][b]){
   int i=I[z],j=I[z-1];T x=s[i];x[h]^=s[j][h];if(i<j)swap(i,j);
   s.erase(s.begin()+i);s.erase(s.begin()+j);if(nonzero(x))s.push_back(x);again=true;break;
  }
 }}
}
vector<Pivot> choices(S&s,vector<Pivot>&mix){vector<Pivot>M;for(int h=0;h<3;h++){
 vector<int>I(s.size());for(int i=0;i<(int)s.size();i++)I[i]=i;
 sort(I.begin(),I.end(),[&](int i,int j){return s[i][h]<s[j][h];});
 for(int x=0;x<(int)I.size();x++)for(int y=x+1;y<(int)I.size()&&s[I[x]][h]==s[I[y]][h];y++){
   Pivot e{I[x],I[y],h};M.push_back(e);
   if(alive(s[I[x]])!=alive(s[I[y]]) || bridge(s[I[x]]) || bridge(s[I[y]]))mix.push_back(e);
 }}return M;}
U sig(S const&s){vector<T>q=s;sort(q.begin(),q.end());U h=0x9E3779B97F4A7C15ULL;
 for(auto a:q)for(U x:a){x=(x^(x>>30))*0xBF58476D1CE4E5B9ULL;x=(x^(x>>27))*0x94D049BB133111EBULL;h^=(x^(x>>31))+(h<<6)+(h>>2);}return h;}
pair<int,int> score(S const&s,Task&j){int k=0,d=0;for(T t:s){auto p=P(t);if(nonzero(p)){k++;d+=novel(p,j);}}return {k,d};}
void output(S const&s,int idx,int save,int w,int d,const string& prefix){string name=prefix+"-"+to_string(save)+"-cr"+to_string(w)+"-new"+to_string(d)+".txt";
 ofstream out(name);out<<"6 6 8 "<<s.size()<<"\n";int n=0;for(T t:s){assert(nonzero(t));out<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";n+=alive(t);}assert(n==w);
 cout<<"candidate "<<idx<<" parent "<<s.size()<<" projection "<<w<<" new "<<d<<" "<<name<<"\n"<<flush;}
int main(int argc,char**argv){if(argc!=5)return 2;ifstream in(argv[1]);int J;in>>J;vector<Task>A(J);
 for(auto &j:A){int n;in>>n>>j.bw>>j.parentcap>>j.classid;j.init.resize(n);for(T &t:j.init)in>>t[0]>>t[1]>>t[2];for(T t:j.init)if(alive(t))j.base.push_back(P(t));sort(j.base.begin(),j.base.end());assert((int)j.base.size()==j.bw);}
 for(int h=0;h<3;h++){int k;in>>k;for(int l=0;l<k;l++){U v;int q;in>>v>>q;pack[h][v]=q;}assert(!pack[h].empty());}
 int limit=atoi(argv[2]);mt19937_64 g(stoull(argv[3]));string prefix=argv[4];auto now=chrono::steady_clock::now();auto time=[&](){return chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-now).count();};
 vector<vector<S>>pool(J);vector<array<int,5>>peak(J);vector<int>best(J);vector<U>tested(J),accepted(J);vector<unordered_set<U>>Seen(J);int saved=0;
 for(int i=0;i<J;i++)best[i]=A[i].bw;
 for(int rep=0;time()<limit;rep++){
  int j=g()%J;Task&q=A[j];auto &B=pool[j];S s=(B.empty()||g()%5==0)?q.init:B[g()%B.size()];auto [r0,d0]=score(s,q);
  for(int step=0;step<125;step++){
   tested[j]++;vector<Pivot>mix;auto f=choices(s,mix);int br=0,bd=0,bs=-999999;S out;
   for(int inner=0;inner<8;inner++){
    bool grow=(s.size()<(size_t)q.parentcap&&g()%6==0)||f.empty();
    if(grow && s.size()>=(size_t)q.parentcap)continue;
    int i,k,h,z=g()%2;S u=s;
    if(grow){i=g()%s.size();k=g()%s.size();h=g()%3;if(i==k||s[i][h]==s[k][h])continue;
      T t=s[i];u[i][h]^=s[k][h];t[h]=s[k][h];u.push_back(t);flip(u,u.size()-1,k,h,z);
    }else{
      auto e=(!mix.empty()&&g()%3)?mix[g()%mix.size()]:f[g()%f.size()];i=e[0];k=e[1];h=e[2];if(g()%2)swap(i,k);flip(u,i,k,h,z);
    }
    auto [r,d]=score(u,q);
    if(r>q.bw+5||r>r0+2)continue;
    int bridge0=0;for(T t:u)bridge0+=bridge(t);
    int v= -22*(r-q.bw)+11*d+2*bridge0-(int(u.size())-int(s.size())+int(grow))*3+(g()%12);
    if(v<=bs)continue;
    bs=v;out=move(u);br=r;bd=d;
   }
   if(out.empty())continue;reduce(out);tie(br,bd)=score(out,q);
   if(out.size()>(size_t)q.parentcap||br>q.bw+4||br>r0+1)continue;
   if(br>r0&&g()%3)continue;
   if(!Seen[j].insert(sig(out)).second)continue;
   accepted[j]++;s=move(out);r0=br;d0=bd;
   if(br<best[j]){best[j]=br;output(s,j,saved++,br,bd,prefix);if(br<=152)return 0;}
   assert(br>=q.bw&&br<q.bw+5);int &t=peak[j][br-q.bw];
   if(bd>t){t=bd;if(saved<150&&(bd>=5||br<=q.bw+1))output(s,j,saved++,br,bd,prefix);}
   if(bd>0&&g()%4==0){if(B.size()<120)B.push_back(s);else B[g()%B.size()]=s;}
   if(Seen[j].size()>35000)Seen[j].clear();
   if(time()>=limit)break;
  }
 }
 for(int j=0;j<J;j++){cout<<"finished "<<j<<" attempts "<<tested[j]<<" states "<<accepted[j]<<" best "<<best[j]<<" novelty ";for(int k:peak[j])cout<<k<<" ";cout<<"\n";}
}
