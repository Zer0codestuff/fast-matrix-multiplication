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
struct E{
 std::array<U,64>b{};U mask=0;int r=0;
 U red(U x)const{for(U t=x&mask;t;t=x&mask)x^=b[63-__builtin_clzll(t)];return x;}
 bool add(U x){x=red(x);if(!x)return false;int j=63-__builtin_clzll(x);b[j]=x;mask|=U(1)<<j;++r;return true;}
};
U flat(int u,int v,int n){U w=0;for(int j=0;u;u>>=1,j++)if(u&1)w|=U(v)<<(j*n);return w;}
uint64_t hash0(U z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;z*=0x94d049bb133111ebULL;return z^(z>>31);}
using T3=std::array<U,3>;
struct H3{size_t operator()(T3 const&x)const{return hash0(x[0]+37*x[1]+101*x[2]);}};
struct H2{size_t operator()(std::array<U,2> const&x)const{return hash0(x[0]+293*x[1]);}};
int main(int argc,char**argv){
 int m,n,r,sets;std::cin>>m>>n>>r>>sets;E A;std::vector<U>S(r);for(auto&x:S){std::cin>>x;A.add(x);}if(A.r!=r)return 3;
 std::unordered_map<U,std::vector<U>> D;D.reserve(64000);
 for(int u=1;u<(1<<m);u++)for(int v=1;v<(1<<n);v++){U w=flat(u,v,n);D[A.red(w)].push_back(w);}
 E O;for(U w:D[0])O.add(w);std::vector<U>Q;std::vector<std::vector<U>>V;
 for(auto const&it:D)if(it.first)Q.push_back(it.first);std::sort(Q.begin(),Q.end());
 size_t size=1<<18,mask=size-1;std::vector<U>K(size);std::vector<int>I(size,-1);
 for(unsigned i=0;i<Q.size();i++){U x=Q[i];size_t j=hash0(x)&mask;while(K[j])j=(j+1)&mask;K[j]=x;I[j]=i;V.push_back(D[x]);}
 auto at=[&](U x){if(!x)return -1;size_t j=hash0(x)&mask;while(K[j]&&K[j]!=x)j=(j+1)&mask;return I[j];};
 std::vector<std::vector<U>>W(Q.size());std::vector<U>Rep(Q.size());std::vector<unsigned>productive,extra2;
 for(unsigned t=0;t<Q.size();t++){
    Rep[t]=O.red(V[t][0]);E E0;for(U x:V[t])E0.add(O.red(x)^Rep[t]);for(U u:E0.b)if(u)W[t].push_back(u);if(E0.r)productive.push_back(t);if(E0.r>2){std::cout<<"INCOMPLETE: fiber extra rank exceeds 2 at "<<Q[t]<<" rank "<<E0.r<<std::endl;return 0;}if(E0.r==2)extra2.push_back(t);
 }
 auto start=std::chrono::steady_clock::now();double cap=argc>=2?std::stod(argv[1]):100;
 auto secs=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 std::vector<T3>two,tri;std::vector<std::vector<unsigned>>incident(Q.size());std::unordered_set<std::array<U,2>,H2>triset,twoset;
 auto append2=[&](U q,U w,int r0){std::array<U,3>Qu={q,w,q^w};std::sort(Qu.begin(),Qu.end());if(twoset.emplace(std::array<U,2>{Qu[0],Qu[1]}).second)two.push_back({Qu[0],Qu[1],U(r0)});};
 auto addfiber=[&](E &B,int i){if(i<0)return;B.add(Rep[i]);for(U w:W[i])B.add(w);};
 auto addincident=[&](unsigned i,unsigned j,unsigned k){incident[i].push_back(j);incident[i].push_back(k);incident[j].push_back(i);incident[j].push_back(k);incident[k].push_back(i);};
 bool complete2=true;unsigned tc=0;
 for(unsigned i=0;i<Q.size();i++){
    if(secs()>cap*.37){complete2=false;break;}
    U a=Q[i];for(unsigned j=i+1;j<Q.size();j++){
       U z=a^Q[j];if(z<=Q[j])continue;int k=at(z);if(k<0)continue;++tc;
       int p=W[i].size()+W[j].size()+W[k].size();if(!p&&!(Rep[i]^Rep[j]^Rep[k]))continue;
       E T;addfiber(T,i);addfiber(T,j);addfiber(T,k);
       if(T.r>=3){addincident(i,j,k);tri.push_back({a,Q[j],z});triset.emplace(std::array<U,2>{a,Q[j]});}
       if(T.r>=4)append2(a,Q[j],T.r);

    }
 }
 auto pair=[&](unsigned i,unsigned j){
    if(i==j||at(Q[i]^Q[j])>=0)return;
    E T;addfiber(T,i);addfiber(T,j);if(T.r>=4)append2(Q[i],Q[j],T.r);
 };
 for(unsigned i:extra2)for(unsigned j=0;j<Q.size();j++)pair(i,j);
 for(unsigned i:productive)for(unsigned j:productive)if(i<j)pair(i,j);
 std::sort(two.begin(),two.end(),[](auto const&a,auto const&b){return a[2]>b[2];});
 std::cout<<"base2 "<<two.size()<<" triangles "<<tc<<" productive "<<tri.size()<<" complete "<<complete2<<" seconds "<<secs()<<std::endl;
 auto sp3=[](U a,U b,U c){std::array<U,8>Z{0,a,b,a^b,c,a^c,b^c,a^b^c};std::sort(Z.begin(),Z.end());return Z;};
 auto ranktri=[&](U a,U b){std::array<U,3>W{a,b,a^b};std::sort(W.begin(),W.end());return triset.contains(std::array<U,2>{W[0],W[1]});};
 std::unordered_set<T3,H3>G,failed;std::vector<std::array<U,8>>BIG3;uint64_t n3=0,strong3=0,fano3=0;int best3=0,best4=0;
 auto consider=[&](U a,U b,U x,int ty,E const&B0){
    if(!x||x==a||x==b||x==(a^b))return;
    ++n3;std::array<int,4>idx{};unsigned j=0;int upper=B0.r;
    for(U q:{x,x^a,x^b,x^a^b}){int i=at(q);if(i>=0){upper+=1+W[i].size();idx[j++]=i;}}
    if(upper<7)return;
    E E0=B0;for(unsigned i=0;i<j;i++)addfiber(E0,idx[i]);best3=std::max(best3,E0.r);
    if(E0.r<7)return;
    auto c=sp3(a,b,x);T3 K{c[1],c[2],c[4]};
    if(G.insert(K).second){BIG3.push_back(c);if(ty)++strong3;else ++fano3;}
 };
 std::unordered_map<U,std::vector<U>>paircache;paircache.reserve(4096);
 auto pairs=[&](U d)->std::vector<U>const&{
    auto r=paircache.find(d);if(r!=paircache.end())return r->second;
    std::vector<U>v;for(U q:Q)if((q^d)>q&&at(q^d)>=0)v.push_back(q);
    return paircache.emplace(d,std::move(v)).first->second;
 };
 unsigned processed2=0,processedf=0;bool complete3=true;
 for(auto const&q:two){
    if(secs()>cap*.70){complete3=false;break;}++processed2;
    U a=q[0],b=q[1],c=a^b;E B0;for(U y:{a,b,c})addfiber(B0,at(y));
    for(unsigned i:productive)consider(a,b,Q[i],1,B0);
    if(q[2]==4){
       U d=0;for(U e:{a,b,c}){int i=at(e);if(i>=0&&!W[i].empty()){d=e;break;}}if(!d)return 5;
       for(U x:pairs(d))consider(a,b,x,1,B0);
    }else if(q[2]==5){
       for(U d:{a,b,c})for(U x:pairs(d))consider(a,b,x,1,B0);
    }else{
       for(U x:Q)consider(a,b,x,1,B0);
    }
 }
 for(auto const&q:tri){
    if(secs()>cap*.79){complete3=false;break;}++processedf;
    U a=q[0],b=q[1],c=q[2];unsigned i=at(a),j=at(b),k=at(c),v=i;E B0;for(int z:{(int)i,(int)j,(int)k})addfiber(B0,z);
    if(incident[j].size()<incident[v].size())v=j;if(incident[k].size()<incident[v].size())v=k;
    for(unsigned h:incident[v]){
       U x=Q[h];if(x==a||x==b||x==c)continue;
       if(!ranktri(a,x)||!ranktri(b,x)||!ranktri(c,x))continue;
       if(!ranktri(a,x^b)||!ranktri(b,x^a)||!ranktri(c,x^a))continue;
       consider(a,b,x,0,B0);
    }
 }
 std::cout<<"base3 "<<BIG3.size()<<" strong "<<strong3<<" fano "<<fano3<<" processed2 "<<processed2<<" processed_fano "<<processedf<<" cache "<<paircache.size()<<" evaluated3 "<<n3<<" best3 "<<best3<<" complete "<<complete3<<" seconds "<<secs()<<std::endl;
 unsigned processed3=0;uint64_t n4=0;bool complete4=true;
 int target=r+4-O.r;
 int min_high=1;
 if(complete3&&best3>6)min_high=(7*target-90+(best3-7))/(best3-6);
 if(min_high<1)min_high=1;
 std::unordered_map<T3,unsigned,H3>Index;
 std::unordered_map<std::array<U,2>,std::vector<unsigned>,H2>Adj;
 auto planes2=[](std::array<U,8>const&B){std::vector<std::array<U,2>>J;
   for(int i=1;i<8;i++)for(int j=i+1;j<8;j++)if((B[i]^B[j])>B[j])J.push_back({B[i],B[j]});return J;};
 if(min_high>1){
    Index.reserve(BIG3.size()*2);Adj.reserve(BIG3.size()*4);
    for(unsigned j=0;j<BIG3.size();j++){
       auto const&B=BIG3[j];Index[{B[1],B[2],B[4]}]=j;
       for(auto z:planes2(B))Adj[z].push_back(j);
    }
 }
 std::cout<<"min_high "<<min_high<<" adjacency "<<Adj.size()<<std::endl;
 for(auto const&B:BIG3){
    if(secs()>cap){complete4=false;break;}unsigned current=processed3++;
    E E0;for(U z:B)addfiber(E0,at(z));int need=r+4-O.r-E0.r;
    if(need<=0)return 9;
    auto ext=[&](U x){
       U a=x;for(U b:B)if(a==b)return false;++n4;
       std::array<int,8>J;unsigned t=0;int bound=E0.r;
       for(U b:B){int i=at(a^b);if(i>=0){J[t++]=i;bound+=1+W[i].size();}}
       if(bound<r+4-O.r)return false;
       E E1=E0;for(unsigned i=0;i<t;i++)addfiber(E1,J[i]);
       if(E1.r>best4){best4=E1.r;std::cout<<"improve "<<best4<<" basis";for(U u:B)std::cout<<" "<<u;std::cout<<" "<<a<<"\n";}
       if(E1.r<r+4-O.r)return false;
       E VV;std::vector<U>keep;for(U w:D[0])if(VV.add(w))keep.push_back(w);
       for(U b:B)for(U j:{b,b^a}){auto it=D.find(j);if(it!=D.end())for(U y:it->second)if(VV.add(y))keep.push_back(y);}
       if(VV.r>r+4)std::abort();for(U y:S)if(VV.red(y))std::abort();
       std::cout<<"WIN "<<keep.size()<<"\n";for(U y:keep)std::cout<<"basis "<<y<<"\n";return true;
    };
    if(min_high>1){
       std::unordered_set<U>seen;seen.reserve(64);
       for(auto z:planes2(B))for(unsigned u:Adj[z]){
          if(u<=current)continue;
          auto const&H=BIG3[u];U a=0;
          for(U h:H)if(!std::binary_search(B.begin(),B.end(),h)){a=h;break;}
          if(!a)return 10;
          for(U b:B)a=std::min(a,a^b);
          if(!seen.insert(a).second)continue;
          unsigned high=0,min_id=current;
          std::array<U,16>S0{};std::array<U,4>JJ{B[1],B[2],B[4],a};
          for(int q=1;q<16;q++)S0[q]=S0[q&(q-1)]^JJ[__builtin_ctz(q)];
          for(int f=1;f<16;f++){
             std::array<U,8>P{};int k=0;
             for(int q=0;q<16;q++)if(!(__builtin_popcount(f&q)&1))P[k++]=S0[q];
             std::sort(P.begin(),P.end());auto t=Index.find({P[1],P[2],P[4]});
             if(t!=Index.end()){++high;min_id=std::min(min_id,t->second);}
             if(min_id<current)break;
          }
          if(min_id==current&&high>=(unsigned)min_high&&ext(a))return 0;
       }
       continue;
    }
    for(unsigned i:productive)if(ext(Q[i]))return 0;
    if(need>=5){
       U q=0;size_t bestn=size_t(-1);
       for(U d:B)if(d){auto it=paircache.find(d);if(it!=paircache.end()&&it->second.size()<bestn){bestn=it->second.size();q=d;}}
       if(!q){for(U d:B)if(d){int j=at(d);if(j>=0&&!W[j].empty()){q=d;break;}}}
       if(!q)q=B[1];
       for(U x:pairs(q))if(ext(x))return 0;
    }else if(need>=2){for(U d:B)if(d)for(U x:pairs(d))if(ext(x))return 0;}
    else for(U x:Q)if(ext(x))return 0;
 }
 std::cout<<"DONE "<<complete2<<" "<<complete3<<" "<<complete4<<" "<<processed3<<" "<<BIG3.size()<<" "<<n4<<" "<<best4<<" seconds "<<secs()<<std::endl;
}
