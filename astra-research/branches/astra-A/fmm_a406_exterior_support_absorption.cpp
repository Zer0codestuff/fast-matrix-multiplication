#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t;
struct B {
 std::array<U,64>A{};unsigned r=0;
 bool add(U x){while(x){auto i=__builtin_ctzll(x);if(!A[i]){A[i]=x;r++;return true;}x^=A[i];}return false;}
 U red(U x)const{for(unsigned i=0;i<64;i++)if(A[i]&&(x>>i&1))x^=A[i];return x;}
};
struct E {U u,v,z;};
std::vector<U> V;std::vector<E> E0;unsigned size,limit,cap;int k;
U done=0,absorbed=0,dependent=0,dominance=0,open=0;bool closed=false;
std::chrono::steady_clock::time_point start;
unsigned C[10];
void test(){
 if(++done%256==0&&(done>=limit||std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>=cap)){closed=true;return;}
 bool dom=false;for(auto&a:E0){bool ok=true;for(int j=0;j<k;j++){const auto &b=E0[C[j]];if(a.u!=b.u&&a.v!=b.v){ok=false;break;}}if(ok){dom=true;break;}}
 if(dom){dominance++;return;}
 B H;for(int j=1;j<k;j++)H.add(E0[C[j]].z^E0[C[0]].z);
 if(H.r!=(unsigned)k-1){dependent++;std::cout<<"DEP ";for(int j=0;j<k;j++)std::cout<<C[j]<<' ';std::cout<<'\n';return;}
 B Z;std::vector<unsigned>R;std::map<U,std::vector<unsigned>>M;
 for(unsigned i=0;i<V.size();i++){U q=H.red(V[i]);if(q)M[q].push_back(i);else if(Z.add(V[i]))R.push_back(i);}
 std::vector<unsigned>F;
 if(Z.r==H.r)F=R;
 else for(auto&m:M){
  if(Z.r+m.second.size()<(unsigned)k)continue;B W=Z;std::vector<unsigned>J=R;
  for(auto j:m.second)if(W.add(V[j]))J.push_back(j);
  if(W.r==(unsigned)k){F=std::move(J);break;}
 }
 if(F.empty()){open++;return;}
 absorbed++;std::cout<<"ABS ";for(int j=0;j<k;j++)std::cout<<C[j]<<' ';std::cout<<"| ";for(auto j:F)std::cout<<j<<' ';std::cout<<'\n';
}
void DFS(int depth,unsigned old){
 if(closed)return;if(depth==k){test();return;}
 for(unsigned j=old;j+(k-depth)<=E0.size();j++){
  const auto&t=E0[j];bool ok=true;
  for(int i=0;i<depth;i++)if(E0[C[i]].u==t.u||E0[C[i]].v==t.v){ok=false;break;}
  if(ok){C[depth]=j;DFS(depth+1,j+1);if(closed)return;}
 }
}
int main(){unsigned m;std::cin>>size>>m>>k>>cap>>limit;V.resize(size);for(auto&v:V)std::cin>>v;E0.resize(m);for(auto&e:E0)std::cin>>e.u>>e.v>>e.z;
 start=std::chrono::steady_clock::now();DFS(0,0);
 std::cout<<"DONE "<<(!closed)<<" visited "<<done<<" dominance "<<dominance<<" dependent "<<dependent<<" absorbed "<<absorbed<<" open "<<open<<" elapsed "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<'\n';
}
