#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <cstdint>
#include <cstdlib>
using U=uint64_t;
struct Space{
  std::array<U,64> row{};
  U mask=0;int rank=0;
  U red(U x)const{
    for(U q;(q=x&mask);){int j=63-__builtin_clzll(q);x^=row[j];}return x;
  }
  void add(U x){x=red(x);if(!x)return;int p=63-__builtin_clzll(x);row[p]=x;mask|=U(1)<<p;++rank;}
};
U matrix(int a,int b){U x=0;for(int i=0;i<8;i++)if(a>>i&1)x|=U(b)<<(8*i);return x;}
struct Bucket{
  U q;
  std::vector<U> v;
  int incr=0;
};
int main(){
  std::array<U,8> W;for(auto& x:W)if(!(std::cin>>x))return 1;
  std::vector<U> all;for(int a=1;a<256;a++)for(int b=1;b<256;b++)all.push_back(matrix(a,b));
  int k=0,light,r14=0,r13=0,checked=0;long tot=0;
  while(std::cin>>light){
    std::array<int,8>A,B;for(auto& x:A)std::cin>>x;for(auto& x:B)std::cin>>x;
    U sum=0;Space D;
    for(int i=0;i<8;i++){U u=matrix(A[i],B[i]);D.add(u);sum^=u;}
    U I=0;for(int i=0;i<8;i++)if(light>>i&1)I^=W[i];
    if(D.rank!=8||sum!=I)return 2;
    Space H=D;for(U x:W)H.add(x);
    if(H.rank!=13)return 3;
    std::vector<Bucket>Bk;
    std::unordered_map<U,int> tag;
    Space C=D;
    for(U r:all){
      U z=H.red(r);
      if(!z)C.add(r);
      else {
        auto [it,ok]=tag.emplace(z,Bk.size());
        if(ok)Bk.push_back({z,{}});
        Bk[it->second].v.push_back(r);
      }
    }
    if(C.rank!=8)return 4;
    std::vector<int> heavy;int mx=0,high=8;
    for(int i=0;i<(int)Bk.size();i++){
      auto& u=Bk[i];
      if(u.v.size()==1)u.incr=1;
      else {
        Space E=C;for(U z:u.v)E.add(z);
        u.incr=E.rank-C.rank;
      }
      mx=std::max(mx,u.incr);
      if(u.incr>=2)heavy.push_back(i);
      if(C.rank+u.incr>=14)return 5;
    }
    // q <=2 excluded directly: 8+3*2 <15.
    if(mx>2)return 8;
    for(int i:heavy){
      auto& a=Bk[i];Space J=C;for(U z:a.v)J.add(z);
      if(J.rank!=10)return 9;
      struct Cos{U m;int x,y,r;};
      std::vector<Cos> V;
      std::unordered_map<U,int> to;
      for(int j=0;j<(int)Bk.size();j++)if(j!=i){
        U z=Bk[j].q,zz=z^a.q;auto it=tag.find(zz);
        int k0=it==tag.end()?-1:it->second;
        if(k0>=0&&zz<z)continue;
        int r=1;
        if(Bk[j].v.size()!=1||k0>=0){
          auto B=J;for(U x:Bk[j].v)B.add(x);
          if(k0>=0)for(U x:Bk[k0].v)B.add(x);
          r=B.rank-J.rank;
        }
        V.push_back({std::min(z,zz),j,k0,r});
      }
      std::sort(V.begin(),V.end(),[](auto&v,auto&w){return v.r>w.r;});
      for(int j=0;j<(int)V.size();j++)to[V[j].m]=j;
      for(int j=0;j<(int)V.size()&&3*V[j].r>=6;j++){
        for(int k0=j+1;k0<(int)V.size()&&V[j].r+2*V[k0].r>=6;k0++){
          U z=V[j].m^V[k0].m;auto it=to.find(z);
          int k1=it==to.end()?-1:it->second;
          if(k1>=0&&k1<k0)continue;
          if(V[j].r+V[k0].r+(k1<0?0:V[k1].r)<6)continue;
          Space G=J;
          for(int z:{j,k0,k1})if(z>=0){
            for(U x:Bk[V[z].x].v)G.add(x);
            if(V[z].y>=0)for(U x:Bk[V[z].y].v)G.add(x);
          }
          ++tot;high=std::max(high,G.rank);
          if(G.rank>=16){std::cout<<"UNEXPECTED 16-dimensional superset at "<<k<<'\n';return 6;}
        }
      }
    }
    if(high==14)r14++;if(high==13)r13++;
    if(k%48==0)std::cout<<"octad "<<k<<" heavy2 "<<heavy.size()<<" maxbucket "<<mx<<" tested_planes "<<tot<<"\n";
    ++k;
  }
  if(k!=324)return 7;
  std::cout<<"all "<<k<<" certified rank13 octads exclude rank16; "<<tot<<" relevant pair scans; maxrank14 "<<r14<<" maxrank13 "<<r13<<"\n";
}
