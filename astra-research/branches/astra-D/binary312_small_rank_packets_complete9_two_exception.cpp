#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_set>
#include <tuple>
using namespace std;
using u=uint64_t;
struct X{
 u a,b;unsigned packed;
 bool operator<(const X&o)const{return tie(a,b,packed)<tie(o.a,o.b,o.packed);}
};
struct flat2{
 struct E {u a,b;unsigned st,en;};
 vector<E>H;
 unsigned maskF;
 flat2(size_t n){size_t k=1;while(k<n*4/3)k*=2;H.resize(k);maskF=k-1;}
 static u hash(u x,u y){x^=y*0x9e3779b97f4a7c15ull;x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
 const E* get(u a,u b)const{unsigned m=hash(a,b)&maskF;while(H[m].en){if(H[m].a==a&&H[m].b==b)return &H[m];m=(m+1)&maskF;}return nullptr;}
 void set(u a,u b,unsigned i,unsigned j){unsigned m=hash(a,b)&maskF;while(H[m].en)m=(m+1)&maskF;H[m]={a,b,i,j};}
};
struct tri {
 u R[9]{};int m[9]{},r=0,dep=0;
 void add(u x,int f){for(int j=0;j<r&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1){x^=R[j];f^=m[j];}
   if(x){R[r]=x;m[r]=f;r++;}else dep|=f;}
};
using T=array<u,3>;
struct hash9 {
 size_t operator()(const array<int,9>& t)const{u r=0x9e3779b97f4a7c15ull;for(int x:t)r^=(x+r*0x2036a68cb59663bfULL)<<1;return r;}
};
vector<T>A;
unordered_set<array<int,9>,hash9>S;
size_t pass=0,cand=0;
void emit(const vector<int>& F,array<int,6> j,int m){
 array<int,9>D{};int n=0;for(int i:F)D[n++]=i;for(int i=0;i<m;i++)D[n++]=j[i];if(n!=9)abort();
 sort(D.begin(),D.end());
 for(int i=1;i<9;i++)if(D[i]==D[i-1])return;
 ++cand;
 tri Q[3];
 for(int h=0;h<3;h++){
   for(int i=0;i<9;i++)Q[h].add(A[D[i]][h],1<<i);
   if(Q[h].r>7)return;
 }
 for(int i=0;i<9;i++)if((!(Q[0].dep>>i&1))+(!(Q[1].dep>>i&1))+(!(Q[2].dep>>i&1))>=2)return;
 if(!S.insert(D).second)return;
 ++pass;for(int i:D)cout<<i<<' ';cout<<'\n';
}
int main(){
 int n;cin>>n;A.resize(n);
 vector<pair<int,int>> D[3];
 for(int i=0;i<n;i++)cin>>A[i][0]>>A[i][1]>>A[i][2];
 for(int a=0;a<3;a++)for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(A[i][a]==A[j][a])D[a].emplace_back(i,j);
 for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){
  vector<X>V;V.reserve(n*(n-1)*(n-2)/6);
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
   V.push_back({A[i][a]^A[j][a]^A[k][a],A[i][b]^A[j][b]^A[k][b],unsigned((i<<18)|(j<<9)|k)});
  sort(V.begin(),V.end());flat2 H(V.size());
  for(size_t l=0;l<V.size();){
    size_t r=l+1;while(r<V.size()&&V[r].a==V[l].a&&V[r].b==V[l].b)r++;
    H.set(V[l].a,V[l].b,l,r);l=r;
  }
  size_t dis=0,over=0;
  auto unpack=[](unsigned x){return array<int,3>{int(x>>18),int((x>>9)&511),int(x&511)};};
  for(auto [i,j]:D[a])for(auto [k,l]:D[b]){
   vector<int>F={i,j,k,l};sort(F.begin(),F.end());F.erase(unique(F.begin(),F.end()),F.end());
   if(F.size()<3)continue;
   u x=A[i][a],y=A[k][b];for(int c:F){x^=A[c][a];y^=A[c][b];}
   auto yes=[&](int i){return binary_search(F.begin(),F.end(),i);};
   if(F.size()==4){
     dis++;
     for(int i=0;i<n;i++)if(!yes(i))for(int j=i+1;j<n;j++)if(!yes(j)){
       auto R=H.get(x^A[i][a]^A[j][a],y^A[i][b]^A[j][b]);if(!R)continue;
       for(unsigned k=R->st;k<R->en;k++){
         auto q=unpack(V[k].packed);if(j>=q[0]||yes(q[0])||yes(q[1])||yes(q[2]))continue;
         emit(F,{i,j,q[0],q[1],q[2],0},5);
       }
     }
   }else{
     over++;
     for(const X& c:V){
       auto R=H.get(x^c.a,y^c.b);if(!R)continue;
       auto q=unpack(c.packed);if(yes(q[0])||yes(q[1])||yes(q[2]))continue;
       for(unsigned k=R->st;k<R->en;k++){
         auto p=unpack(V[k].packed);if(q[2]>=p[0]||yes(p[0])||yes(p[1])||yes(p[2]))continue;
         emit(F,{q[0],q[1],q[2],p[0],p[1],p[2]},6);
       }
     }
   }
  }
  cerr<<"axes "<<a<<' '<<b<<" dup disjoint "<<dis<<" shared "<<over<<" cand "<<cand<<" pass "<<pass<<endl;
 }
}
