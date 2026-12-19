// Completely arbitrary one-term replacement, plus tangent-generated residual for a second deleted term.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
#include <chrono>
using namespace std;
template<int N> struct Vec {
 array<uint64_t,(N+63)/64> a{};
 bool test(int k)const{return (a[k>>6]>>(k&63))&1;}
 void set(int k){a[k>>6]|=uint64_t(1)<<(k&63);}
 int hi()const{for(int j=int(a.size())-1;j>=0;--j)if(a[j])return 64*j+63-__builtin_clzll(a[j]);return -1;}
 void add(const Vec&v){for(unsigned j=0;j<a.size();j++)a[j]^=v.a[j];}
 friend Vec operator^(Vec x,const Vec&y){x.add(y);return x;}
};
using V=Vec<1600>;using Q=Vec<640>;using W=Vec<200>;
using Term=array<uint32_t,3>;const array<int,3>D{8,10,20};
template<int N,int M>struct Elim{
 array<int,N> loc;vector<Vec<N>> v;vector<Vec<M>> rep;
 Elim(){loc.fill(-1);v.reserve(N);rep.reserve(N);}
 void push(Vec<N>x, Vec<M> y={}){for(int k;(k=x.hi())>=0;){int p=loc[k];if(p<0){loc[k]=v.size();v.push_back(x);rep.push_back(y);return;}x.add(v[p]);y.add(rep[p]);}}
 bool solve(Vec<N>x,Vec<M>&y)const{for(int k;(k=x.hi())>=0;){int p=loc[k];if(p<0)return false;x.add(v[p]);y.add(rep[p]);}return true;}
 Vec<N> rem(Vec<N>x)const{Vec<N>y;for(int k;(k=x.hi())>=0;){int p=loc[k];if(p<0){y.set(k);x.a[k>>6]^=uint64_t(1)<<(k&63);}else x.add(v[p]);}return y;}
};
V te(Term t){
 V v;for(uint32_t a=t[0];a;a&=a-1)
   for(uint32_t b=t[1];b;b&=b-1)
    for(uint32_t c=t[2];c;c&=c-1)
     v.set((__builtin_ctz(a)*10+__builtin_ctz(b))*20+__builtin_ctz(c));
 return v;
}
Q compress(const V&z,const array<int,1600>&loc,int d){
 Q q;for(unsigned i=0;i<z.a.size();++i)
  for(uint64_t a=z.a[i];a;a&=a-1){int k=loc[64*i+__builtin_ctzll(a)];assert(k>=0&&k<d);q.set(k);}
 return q;
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n,a,b,c,r;cin>>n;vector<vector<Term>>S(n);
 for(auto &T:S){cin>>a>>b>>c>>r;assert(a==4&&b==2&&c==5&&r==33);T.resize(r);
 for(int j=0;j<3;j++)for(auto&t:T)for(int k=0;k<D[j];k++){int x;cin>>x;assert(x==0||x==1);t[j]|=uint32_t(x)<<k;}}
 assert(cin);
 int seed=stoi(argv[1]),lo=stoi(argv[2]),hi=stoi(argv[3]),maxA=argc>=5?stoi(argv[4]):255;
 assert(seed>=0&&seed<n&&maxA<=255);
 auto T=S[seed];V target;
 for(int i=0;i<4;i++)for(int j=0;j<2;j++)for(int k=0;k<5;k++)target.set(((i*2+j)*10+j*5+k)*20+k*4+i);
 V total;vector<V>Z;vector<vector<V>>cols(T.size());
 for(size_t t=0;t<T.size();t++){
  auto e=te(T[t]);total.add(e);Z.push_back(e);
  for(int j=0;j<3;j++)for(int d=0;d<D[j];d++){Term x=T[t];x[j]=uint32_t(1)<<d;cols[t].push_back(te(x));}}
 assert((target^total).hi()<0);
 auto start=chrono::steady_clock::now();int id=0;
 for(int p=0;p<33;p++)for(int q=p+1;q<33;q++,id++){
  if(id<lo||id>=hi)continue;
  Elim<1600,1> B;
  for(int t=0;t<33;t++)if(t!=p&&t!=q)for(auto x:cols[t])B.push(x);
  array<int,1600> loc;int d=0;
  for(int k=0;k<1600;k++)loc[k]=B.loc[k]<0?d++:-1;
  assert(d<=640);
  Q h=compress(B.rem(Z[p]^Z[q]),loc,d);assert(h.hi()>=0);
  array<array<Q,200>,8>L;
  for(int i=0;i<8;i++)for(int j=0;j<10;j++)for(int k=0;k<20;k++){
   V e;e.set((i*10+j)*20+k);L[i][j*20+k]=compress(B.rem(e),loc,d);}
  array<Q,200>L_a{};int a=0,unrestricted=0,rank1=0,rkdef=0;
  for(int delta=1;delta<=maxA;delta++){
   int u=__builtin_ctz(unsigned(delta));a^=1<<u;
   for(int j=0;j<200;j++)L_a[j].add(L[u][j]);
   Elim<640,200> E;
   for(int j=0;j<200;j++){W k;k.set(j);E.push(L_a[j],k);}
   W y;
   if(!E.solve(h,y))continue;
   ++unrestricted;
   if(E.v.size()==200){
    int m=0;Term t={uint32_t(a),0,0};bool ok=true;
    for(int j=0;j<10;j++){
     int r=0;for(int k=0;k<20;k++)r|=int(y.test(j*20+k))<<k;
     if(r){if(m&&m!=r)ok=false;m=r;t[1]|=uint32_t(1)<<j;}
    }
    t[2]=m;
    if(ok&&t[1]&&t[2]){
     assert(B.rem(Z[p]^Z[q]^te(t)).hi()<0);
     ++rank1;cout<<"candidate "<<id<<" "<<p<<" "<<q<<" "<<a<<" "<<t[1]<<" "<<t[2]<<" full_rank\n";
    }
   }else{
    ++rkdef;int b=0;array<Q,20>L_b{};
    for(int touch=1;touch<1024;touch++){
     int j=__builtin_ctz(unsigned(touch));b^=1<<j;
     for(int k=0;k<20;k++)L_b[k].add(L_a[j*20+k]);
     Elim<640,20> F;
     for(int k=0;k<20;k++){Vec<20> rep;rep.set(k);F.push(L_b[k],rep);}
     Vec<20> v;
     if(!F.solve(h,v))continue;
     int c=int(v.a[0]);assert(c>0);
     assert(B.rem(Z[p]^Z[q]^te({uint32_t(a),uint32_t(b),uint32_t(c)})).hi()<0);
     ++rank1;cout<<"candidate "<<id<<" "<<p<<" "<<q<<" "<<a<<" "<<b<<" "<<c<<" nullity "<<(20-F.v.size())<<"\n";
    }
   }
  }
  cout<<"pair "<<id<<" "<<p<<" "<<q<<" dimension "<<d<<" arbitrary_matrix_candidates "<<unrestricted<<" deficient "<<rkdef<<" rankone_prefix "<<rank1<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
}
