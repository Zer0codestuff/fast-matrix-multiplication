#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <set>
#include <string>
#include <tuple>
#include <cstdint>
#include <chrono>
using U=uint64_t;
struct E{std::array<U,64>b{};int r=0;U red(U x)const{for(int j=63;j>=0;--j)if(b[j]&&(x>>j&1))x^=b[j];return x;}bool add(U x){x=red(x);if(!x)return false;b[63-__builtin_clzll(x)]=x;++r;return true;}};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
uint64_t hash0(U z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;z*=0x94d049bb133111ebULL;return z^(z>>31);}
using T3=std::array<U,3>;
struct H3{size_t operator()(T3 const&x)const{return hash0(x[0]+37*x[1]+101*x[2]);}};
int main(int argc,char**argv){
 int m,n,r,sets;std::cin>>m>>n>>r>>sets;E A;std::vector<U>S(r);for(auto&x:S){std::cin>>x;A.add(x);}if(A.r!=r)return 3;
 std::unordered_map<U,std::vector<U>> D;D.reserve(64000);
 for(int u=1;u<(1<<m);u++)for(int v=1;v<(1<<n);v++){U w=flat(u,v,n);D[A.red(w)].push_back(w);}
 E O;for(U w:D[0])O.add(w);std::vector<U>Q;std::vector<std::vector<U>>V;
 for(auto const&it:D)if(it.first)Q.push_back(it.first);std::sort(Q.begin(),Q.end());
 size_t size=1<<18,mask=size-1;std::vector<U>K(size);std::vector<int>I(size,-1);
 for(unsigned i=0;i<Q.size();i++){U x=Q[i];size_t j=hash0(x)&mask;while(K[j])j=(j+1)&mask;K[j]=x;I[j]=i;V.push_back(D[x]);}
 auto at=[&](U x){if(!x)return -1;size_t j=hash0(x)&mask;while(K[j]&&K[j]!=x)j=(j+1)&mask;return I[j];};
 std::vector<std::vector<U>>W(Q.size());std::vector<U>Rep(Q.size());int prod=0;
 for(unsigned t=0;t<Q.size();t++){
    Rep[t]=O.red(V[t][0]);E E0;for(U x:V[t])E0.add(O.red(x)^Rep[t]);for(U u:E0.b)if(u)W[t].push_back(u);if(E0.r)++prod;
 }
 auto start=std::chrono::steady_clock::now();double cap=argc>=2?std::stod(argv[1]):40;int min2=argc>=3?std::stoi(argv[2]):5;
 auto secs=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 std::vector<T3>two;std::set<std::array<U,2>>twouniq;bool basecomplete=true;
 auto append2=[&](U q,U w,int r0){std::array<U,3>Qu={q,w,q^w};std::sort(Qu.begin(),Qu.end());if(twouniq.emplace(std::array<U,2>{Qu[0],Qu[1]}).second)two.push_back({Qu[0],Qu[1],U(r0)});};
 for(unsigned i=0;i<Q.size();i++){
    if(secs()>cap*.45){basecomplete=false;break;}
    U a=Q[i];for(unsigned j=i+1;j<Q.size();j++){
       U z=a^Q[j];int k=at(z);if(k>=0&&z<=Q[j])continue;
       int dim=(k>=0?3:2)+W[i].size()+W[j].size()+(k>=0?W[k].size():0);
       if(dim<min2)continue;
       if(k<0&&2+W[i].size()+W[j].size()<min2)continue;
       E T;T.add(Rep[i]);T.add(Rep[j]);if(k>=0)T.add(Rep[k]);for(U x:W[i])T.add(x);for(U x:W[j])T.add(x);if(k>=0)for(U x:W[k])T.add(x);
       if(T.r>=min2)append2(a,Q[j],T.r);
    }
 }
 std::sort(two.begin(),two.end(),[](auto const&a,auto const&b){return a[2]>b[2];});
 std::cout<<"base2 "<<two.size()<<" complete "<<basecomplete<<" seconds "<<secs()<<"\n";
 auto sp3=[](U a,U b,U c){std::array<U,8>Z{0,a,b,a^b,c,a^c,b^c,a^b^c};std::sort(Z.begin(),Z.end());return Z;};
 std::unordered_set<T3,H3>G;std::vector<std::array<U,8>>BIG3;uint64_t examined=0,passed_count=0;unsigned it=0;int best3=0,best4=0;
 for(auto const&q:two){
    if(secs()>cap*.75)break;++it;
    E B2;for(U z:{q[0],q[1],q[0]^q[1]}){int i=at(z);if(i<0)continue;B2.add(Rep[i]);for(U w:W[i])B2.add(w);}if(B2.r!=(int)q[2])return 4;
    for(unsigned t=0;t<Q.size();t++){
       U z=Q[t];if(z==q[0]||z==q[1]||z==(q[0]^q[1]))continue;
       int i0=at(z^q[0]),i1=at(z^q[1]),i2=at(z^q[0]^q[1]);
       if((i0>=0&&(unsigned)i0<t)||(i1>=0&&(unsigned)i1<t)||(i2>=0&&(unsigned)i2<t))continue;
       ++examined;int ub=B2.r+1+W[t].size();for(int i:{i0,i1,i2})if(i>=0)ub+=1+W[i].size();if(ub<7)continue;++passed_count;
       E B3=B2;for(int i:{(int)t,i0,i1,i2})if(i>=0){B3.add(Rep[i]);for(U w:W[i])B3.add(w);}
       best3=std::max(best3,B3.r);if(B3.r<7)continue;
       auto c=sp3(q[0],q[1],z);T3 K{c[1],c[2],c[4]};if(G.insert(K).second)BIG3.push_back(c);
    }
 }
 std::cout<<"base3 "<<BIG3.size()<<" processed2 "<<it<<" examined "<<examined<<" passed_count "<<passed_count<<" best3 "<<best3<<" seconds "<<secs()<<"\n";
 uint64_t ext=0;unsigned bases=0;
 for(auto B:BIG3){
    if(secs()>cap)break;++bases;
    E E0;for(U u:B){int i=at(u);if(i>=0){E0.add(Rep[i]);for(U w:W[i])E0.add(w);}}
    std::unordered_set<U>seen;seen.reserve(48000);
    for(U q:Q){U a=q;for(U b:B)a=std::min(a,q^b);if(!a||!seen.insert(a).second)continue;++ext;
       std::array<int,8>J;unsigned t=0;int bound=E0.r;
       for(U b:B){int i=at(a^b);if(i>=0){J[t++]=i;bound+=1+W[i].size();}}
       if(bound<r+4-O.r)continue;
       E E1=E0;for(unsigned i=0;i<t;i++){E1.add(Rep[J[i]]);for(U w:W[J[i]])E1.add(w);}
       if(E1.r>best4){best4=E1.r;std::cout<<"improve "<<best4<<" basis";for(U u:B)std::cout<<" "<<u;std::cout<<" "<<a<<"\n";}
       if(E1.r>=r+4-O.r){
           E VV;std::vector<U>keep;for(U w:D[0])if(VV.add(w))keep.push_back(w);
           for(U b:B)for(U j:{b,b^a}){auto it=D.find(j);if(it!=D.end())for(U y:it->second)if(VV.add(y))keep.push_back(y);}
           if(VV.r>r+4)return 5;for(U y:S)if(VV.red(y))return 6;
           std::cout<<"WIN "<<keep.size()<<"\n";for(U y:keep)std::cout<<"basis "<<y<<"\n";return 0;
       }
    }
 }
 std::cout<<"DONE "<<basecomplete<<" "<<it<<" "<<two.size()<<" "<<bases<<" "<<BIG3.size()<<" "<<ext<<" "<<best4<<" seconds "<<secs()<<"\n";
}
