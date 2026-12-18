#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using u=uint64_t;
using Bits=vector<u>;
struct Lin{
 array<int,8> b{};
 bool add(int x){while(x){int k=31-__builtin_clz(x);if(b[k])x^=b[k];else{b[k]=x;return true;}}return false;}
 bool independent(int x)const{auto L=*this;return L.add(x);}
};
u tr(u m){u y=0;for(int i=0;i<8;i++)for(int j=0;j<8;j++)if((m>>(8*i+j))&1)y|=1ull<<(8*j+i);return y;}
u outer(int a,int b){u r=0;while(b){int j=__builtin_ctz(b);b&=b-1;r|=u(a)<<(8*j);}return r;}
u outer(int x){return outer(x>>8,x&255);}
struct Record{u r;int q,rank;};
struct Node{
 u p,r;int q;array<uint8_t,256>E{};
 Node(u a,u b,int v):p(a),r(b),q(v){for(int j=1;j<256;j++){int k=__builtin_ctz(j);E[j]=E[j^(1<<k)]^((p>>(8*k))&255);}}
};
bool commute(const Node&a,const Node&b){
 for(int j=0;j<8;j++)if(a.E[(b.p>>(8*j))&255]!=b.E[(a.p>>(8*j))&255])return false;
 return true;
}
struct Graph{
 vector<Node>Z;vector<Bits>A;vector<int>deg;int N=0,K=0;unsigned long long e=0;
 void build(){
  N=Z.size();K=(N+63)/64;A.assign(N,Bits(K));deg.assign(N,0);e=0;
  for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(Z[i].q!=Z[j].q&&Z[i].r!=Z[j].r&&commute(Z[i],Z[j])){
   A[i][j>>6]|=1ull<<(j&63);A[j][i>>6]|=1ull<<(i&63);deg[i]++;deg[j]++;e++;
  }
 }
};
Graph single0;
int light,anchor0,dgoal=0,sgoal=0;
unsigned long long double_visits=0,single_visits=0,partial=0,total_edges=0;
vector<int>SL,DL;
Graph dbl;
void setbit(Bits&B,int x){B[x>>6]|=1ull<<(x&63);}
void del(Bits&B,int x){B[x>>6]&=~(1ull<<(x&63));}
void inter(Bits&B,const Bits&C){for(unsigned j=0;j<B.size();j++)B[j]&=C[j];}
int first(const Bits&B){for(unsigned j=0;j<B.size();j++)if(B[j])return 64*j+__builtin_ctzll(B[j]);return -1;}
void color(const Graph&G,const Bits&Z,vector<pair<int,int>>&o){
 int k=0,v;auto P=Z;
 while(first(P)>=0){
  ++k;auto Q=P;
  while((v=first(Q))>=0){
   del(Q,v);del(P,v);o.emplace_back(v,k);
   for(unsigned j=0;j<Q.size();j++)Q[j]&=~G.A[v][j];
  }
 }
}
int rankfree(const Graph&G,const Bits&B,Lin L,int need){
 int n=0;if(!need)return 0;
 for(unsigned j=0;j<B.size();j++)for(u x=B[j];x;x&=x-1){int v=j*64+__builtin_ctzll(x);if(L.add(G.Z[v].q)&&++n>=need)return n;}
 return n;
}
void report(){
 auto S=outer(anchor0);
 cout<<"VERIFIED normalized rank16 light "<<light<<" dependency "<<dgoal+1<<" anchor "<<anchor0<<" "<<S<<"\n";
 for(int j:DL){auto &x=dbl.Z[j];cout<<"double "<<x.q<<" "<<x.p<<" "<<x.r<<"\n";}
 for(int j:SL){auto &x=single0.Z[j];cout<<"single "<<x.q<<" "<<x.p<<" "<<x.r<<"\n";}
 cout.flush();exit(0);
}
bool singlewalk(Bits B,Lin L){
 ++single_visits;int d=SL.size();int need=sgoal-d;
 if(need<=0){report();return true;}
 if(rankfree(single0,B,L,need)<need)return false;
 if(need==1){for(int j=first(B);j>=0;j=first(B)){del(B,j);if(L.independent(single0.Z[j].q)){SL.push_back(j);report();}}return false;}
 vector<pair<int,int>>C;color(single0,B,C);
 for(auto it=C.rbegin();it!=C.rend();it++){
  auto [j,c]=*it;if(c<need)return false;del(B,j);auto K=L;
  if(!K.add(single0.Z[j].q))continue;
  auto BB=B;inter(BB,single0.A[j]);SL.push_back(j);singlewalk(BB,K);SL.pop_back();
 }
 return false;
}
void complete(Lin L){
 ++partial;if(!sgoal){report();return;}
 Bits B(single0.K);auto S=outer(anchor0);
 for(int j=0;j<single0.N;j++){
  auto &x=single0.Z[j];if(x.r==S||!L.independent(x.q)||single0.deg[j]<sgoal-1)continue;
  bool yes=true;for(int k:DL){auto &y=dbl.Z[k];if(x.r==y.r||!commute(x,y)){yes=false;break;}}
  if(yes)setbit(B,j);
 }
 singlewalk(B,L);
}
void doublewalk(Bits B,Lin L){
 ++double_visits;int d=DL.size(),need=dgoal-d;if(!need){complete(L);return;}
 if(rankfree(dbl,B,L,need)<need)return;
 vector<pair<int,int>>C;color(dbl,B,C);
 for(auto it=C.rbegin();it!=C.rend();it++){
  auto [j,c]=*it;if(c<need)return;del(B,j);auto K=L;
  if(!K.add(dbl.Z[j].q))continue;
  auto BB=B;inter(BB,dbl.A[j]);DL.push_back(j);doublewalk(BB,K);DL.pop_back();
 }
}
void pairs_rank2(u r,auto emit){
 int A=0,B=0;
 for(int j=0;j<8;j++){int c=(r>>(8*j))&255;if(c&&!A)A=c;else if(c&&c!=A){B=c;break;}}
 assert(A&&B);int Z[3]={A,B,A^B},rows[3]={0,0,0};
 for(int j=0;j<8;j++){int c=(r>>(8*j))&255;if(!c)continue;int i=(c==A?0:(c==B?1:2));assert(c==Z[i]);rows[i]|=1<<j;}
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){int k=3-i-j;emit((Z[i]<<8)|(rows[i]^rows[k]));}
}
int main(int argc,char**argv){
 assert(argc>=4);ifstream in(argv[1],ios::binary),dims(argv[2]);assert(in&&dims);dgoal=stoi(argv[3]);sgoal=7-dgoal;assert(dgoal>=1&&dgoal<=7);
 int shift=argc>4?stoi(argv[4]):0,cap=argc>5?stoi(argv[5]):100000;
 int n;dims>>light>>n;vector<int>keys(n);array<int,65536>loc{};for(int i=0;i<n;i++){dims>>keys[i];if(i>=shift&&i<shift+cap)loc[keys[i]]=i+1;}
 vector<vector<Record>>R(n);array<u,256>M{};
 int l,q,d;u a;while(cin>>l>>q>>d>>a){assert(l==light);M[q]=tr(a);}
 long long total=0,k1=0,k2=0;
 Record rec;
 while(in.read(reinterpret_cast<char*>(&rec),sizeof(rec))){
  auto [r,q,k]=rec;
  auto emit=[&](int S){int p=loc[S];if(p)R[p-1].push_back({r,q,k});};
  if(k==2){++k2;pairs_rank2(r,emit);}else{
   assert(k==1);++k1;single0.Z.emplace_back(M[q]^r,r,q);
   int a=0,b=0;for(int j=0;j<8;j++){int z=(r>>(8*j))&255;if(z){assert(!a||z==a);a=z;b|=1<<j;}}
   for(int x=1;x<256;x++){if(x!=b)emit((a<<8)|x);if(x!=a)emit((x<<8)|b);}
  }
 }
 if(sgoal)single0.build();
 cout<<"light "<<light<<" dependency "<<dgoal+1<<" anchor reps "<<n<<" rank1 "<<k1<<" rank2 "<<k2<<" singleton edges "<<single0.e<<"\n";cout.flush();
 for(int i=shift;i<n&&i<shift+cap;i++){
  anchor0=keys[i];u A=outer(anchor0);dbl=Graph{};
  auto &S=R[i];total+=S.size();
  for(auto [r,q,k]:S)dbl.Z.emplace_back(M[q]^r,A^r,q);
  dbl.build();total_edges+=dbl.e;
  Bits B(dbl.K);for(int j=0;j<dbl.N;j++)if(dbl.deg[j]>=dgoal-1)setbit(B,j);
  Lin L;L.add(light);doublewalk(B,L);
  if((i+1)%100==0){cout<<"checked "<<i+1<<" double nodes "<<total<<" edges "<<total_edges<<" double visits "<<double_visits<<" partial "<<partial<<" single visits "<<single_visits<<"\n";cout.flush();}
 }
 cout<<"EXACT no compatible common-anchor completion anchors ["<<shift<<","<<min(n,shift+cap)<<") double nodes "<<total<<" edges "<<total_edges<<" visits "<<double_visits<<" partial "<<partial<<" single visits "<<single_visits<<"\n";
}
