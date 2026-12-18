#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <tuple>
using namespace std;
using u=uint64_t;
struct mask{
 u w[5]{};
 void set(int j){w[j>>6]|=1ull<<(j&63);}
 void unset(int j){w[j>>6]&=~(1ull<<(j&63));}
 bool bit(int j)const{return w[j>>6]>>(j&63)&1;}
 int inter(const mask& a)const{int s=0;for(int k=0;k<5;k++)s+=__builtin_popcountll(w[k]&a.w[k]);return s;}
 mask operator&(const mask&v)const{mask r;for(int k=0;k<5;k++)r.w[k]=w[k]&v.w[k];return r;}
 mask operator|(const mask&v)const{mask r;for(int k=0;k<5;k++)r.w[k]=w[k]|v.w[k];return r;}
 vector<int> elems()const{vector<int>R;for(int k=0;k<5;k++)for(u x=w[k];x;x^=x&-x)R.push_back(64*k+__builtin_ctzll(x));return R;}
};
struct X{
 u key;unsigned v;
 bool operator<(const X&o)const{return tie(key,v)<tie(o.key,o.v);}
};
struct tri {
 u R[8]{};int m[8]{},r=0,dep=0;
 void add(u x,int f){for(int j=0;j<r&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1){x^=R[j];f^=m[j];}
   if(x){R[r]=x;m[r]=f;r++;}else dep|=f;}
 pair<u,int> quotient(u x)const{
   int f=0;for(int j=0;j<r&&x;j++)if(x>>(63-__builtin_clzll(R[j]))&1){x^=R[j];f^=m[j];}
   return {x,f};
 }
};
using triple=array<u,3>;
struct hash8 {
 size_t operator()(const array<int,8>& t)const{
  u r=0x9e3779b97f4a7c15ull;for(int x:t)r^=(x+r*0x2036a68cb59663bfULL)<<1;return r;
 }
};
struct flathash{
 struct E {u key;unsigned start,end;};
 vector<E>H;
 unsigned maskF;
 flathash(size_t n){size_t k=1;while(k<n*4/3)k*=2;H.resize(k);maskF=k-1;}
 static u hash(u x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
 const E* get(u z)const{unsigned m=hash(z)&maskF;while(H[m].end){if(H[m].key==z)return &H[m];m=(m+1)&maskF;}return nullptr;}
 void set(u z,unsigned i,unsigned j){unsigned m=hash(z)&maskF;while(H[m].end)m=(m+1)&maskF;H[m]={z,i,j};}
};
vector<triple>T;unordered_map<u,mask> stock[3];mask ALL;int n;
unordered_set<array<int,8>,hash8>S,SF;
size_t seed_cnt[9]{},eligible=0,pass=0;
void emit(const vector<int>& P){
 int d=P.size();
 array<int,8> key{};
 for(int i=0;i<d;i++)key[i]=P[i]+1;
 if(!S.insert(key).second)return;
 ++seed_cnt[d];
 tri L[3];for(int h=0;h<3;h++){
   for(int j=0;j<d;j++)L[h].add(T[P[j]][h],1<<j);
   if(L[h].r>6)return;
 }
 if(d==8){
   for(int i=0;i<8;i++)if((!(L[0].dep>>i&1))+(!(L[1].dep>>i&1))+(!(L[2].dep>>i&1))>=2)return;
   if(!SF.insert(key).second)return;
   ++pass;for(int z:P)cout<<z<<' ';cout<<'\n';return;
 }
 mask A=ALL;for(int j:P)A.unset(j);
 for(int h=0;h<3;h++)if(L[h].r==6){
   mask C;u x=0;
   for(int j=1;j<64;j++){
     x^=L[h].R[__builtin_ctz(j)];auto z=stock[h].find(x);
     if(z!=stock[h].end())C=C|z->second;
   }
   A=A&C;
 }
 auto E=A.elems();
 vector<array<pair<u,int>,3>>V(n);
 for(int j:E)for(int h=0;h<3;h++)V[j][h]=L[h].quotient(T[j][h]);
 auto probe=[&](int a,int b){
   int D[3]={};
   for(int h=0;h<3;h++){
      auto [q,f]=V[a][h];auto [v,g]=b>=0?V[b][h]:pair<u,int>{0,0};
      if(L[h].r+int(q!=0)+int(v&&v!=q)>6)return;
      D[h]=L[h].dep;
      if(!q)D[h]|=(1<<d)|f;
      if(!v&&b>=0)D[h]|=(2<<d)|g;
      if(q&&q==v)D[h]|=(3<<d)|(f^g);
   }
   for(int i=0;i<8;i++)if((!(D[0]>>i&1))+(!(D[1]>>i&1))+(!(D[2]>>i&1))>=2)return;
   ++eligible;
   array<int,8> v=key;v[d]=a+1;if(b>=0)v[d+1]=b+1;sort(v.begin(),v.end());
   if(!SF.insert(v).second)return;
   ++pass;for(int z:v)cout<<z-1<<' ';cout<<'\n';
 };
 if(d==7){for(int j:E)probe(j,-1);}
 else if(d==6)for(size_t i=0;i<E.size();i++)for(size_t j=i+1;j<E.size();j++)probe(E[i],E[j]);
}
int main(){
 cin>>n;T.resize(n);
 for(int i=0;i<n;i++)for(int h=0;h<3;h++){cin>>T[i][h];stock[h][T[i][h]].set(i);ALL.set(i);}
 for(int h=0;h<3;h++){
   int m;cin>>m;
   vector<pair<int,mask>> C;vector<pair<int,int>> duplicates;
   for(int j=0;j<m;j++){
     int k;cin>>k;mask a;vector<int>j0;
     for(int i=0;i<k;i++){int v;cin>>v;a.set(v);j0.push_back(v);}
     if(k==2)duplicates.emplace_back(j0[0],j0[1]);
     C.push_back({k,a});
   }
   vector<X>V;V.reserve(n*(n-1)*(n-2)/6);
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
     V.push_back({T[i][h]^T[j][h]^T[k][h],unsigned((i<<18)|(j<<9)|k)});
   sort(V.begin(),V.end());
   for(size_t l=0;l<V.size();){
     size_t r=l+1;while(r<V.size()&&V[r].key==V[l].key)r++;
     for(size_t i=l;i<r;i++)for(size_t j=i+1;j<r;j++){
       unsigned x=V[i].v,y=V[j].v;if((y>>18)<=(x&511))continue;
       mask a;for(auto u:{x,y}){a.set(u>>18);a.set((u>>9)&511);a.set(u&511);}
       C.push_back({6,a});
     }
     l=r;
   }
   cerr<<"axis "<<h<<" vectors "<<C.size()<<" pairs "<<duplicates.size()<<" before "<<SF.size()<<endl;
   size_t pairs=0; 
   for(int i=0;i<m;i++)for(size_t j=i+1;j<C.size();j++){
      const auto&[l,A]=C[i];const auto&[r,B]=C[j];int total=l+r-A.inter(B);
      if(total<6||total>8)continue;
      emit((A|B).elems());pairs++;
   }
   cerr<<"axis "<<h<<" normal unions "<<pairs<<" after "<<SF.size()<<endl;
   flathash H(V.size());
   for(size_t l=0;l<V.size();){
     size_t r=l+1;while(r<V.size()&&V[r].key==V[l].key)r++;
     H.set(V[l].key,l,r);l=r;
   }
   unordered_map<u,vector<pair<int,int>>> grouped;
   for(auto [i,j]:duplicates)grouped[T[i][h]].push_back({i,j});
   size_t exception=0;
   for(auto&[q,G]:grouped)for(const auto&z:V){
     const auto*y=H.get(z.key^q);if(!y)continue;
     int k=z.v&511;
     for(unsigned j=y->start;j<y->end;j++){
        unsigned l=V[j].v;if((l>>18)<=k)continue;
        array<int,6>p={int(z.v>>18),int((z.v>>9)&511),k,int(l>>18),int((l>>9)&511),int(l&511)};
        for(auto[a,b]:G){
           if(binary_search(p.begin(),p.end(),a)||binary_search(p.begin(),p.end(),b))continue;
           vector<int>P(p.begin(),p.end());P.push_back(a);P.push_back(b);sort(P.begin(),P.end());
           emit(P);exception++;
        }
     }
   }
   cerr<<"axis "<<h<<" exceptional unions "<<exception<<" after "<<SF.size()<<endl;
 }
 for(int h=6;h<=8;h++)cerr<<"uniqueseed "<<h<<' '<<seed_cnt[h]<<endl;
 cerr<<"eligible helper append "<<eligible<<" no peel "<<pass<<endl;
}
