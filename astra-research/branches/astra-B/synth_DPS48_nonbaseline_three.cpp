#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <algorithm>
using namespace std;
using B=__uint128_t;
struct Rule{int j,a,b; B dst,src; Rule(int j,int a,int b):j(j),a(a),b(b),dst(B(1)<<j),src((B(1)<<a)|(b<0?0:(B(1)<<b))){}};
using Vec=array<int,16>;
struct Hash{size_t operator()(const Vec&A)const noexcept {size_t k=57429;for(int a:A)k=(k^(82725191u+a))*1099511628211ULL;return k;}};
Vec calc(const Vec&A,const Vec&B,int s){Vec R;for(int k=0;k<16;++k)R[k]=A[k]+s*B[k];for(int c:R)if(c){if(c<0)for(int&i:R)i=-i;break;}return R;}
int anz(const Vec&A){for(int i=0;i<16;++i)if(A[i])return i;return -1;}
bool prop(const Vec&A,const Vec&B){int i=anz(A),j=anz(B);if(i!=j||i==-1)return false;for(int k=i+1;k<16;++k)if((long long)A[k]*B[i]!=(long long)B[k]*A[i])return false;return true;}
struct K{Vec v;vector<tuple<int,int,int>>rules;};
int main(int argc,char**argv){
int n,r,H,z;cin>>n>>r>>H>>z; B I=(B(1)<<n)-1,N=(B(1)<<r)-1,C0=B(1)<<r,C1=B(1)<<(r+1),target=0;unordered_map<Vec,int,Hash>U;
vector<Vec>base(r);for(int i=0;i<r;++i){int t;cin>>t;if(t)target|=B(1)<<i;for(int&x:base[i])cin>>x;U.emplace(base[i],i);}
vector<int>del;for(int i=n;i<r;++i)if(!(target>>i&1))del.push_back(i);
vector<Rule>R;for(int i=0;i<z;++i){int j,a,b;cin>>j>>a>>b;R.emplace_back(j,a,b);}
vector<K>K0(H);
for(auto&C:K0){int k;cin>>k;for(int&x:C.v)cin>>x;while(k--){int j,a,b;cin>>j>>a>>b;C.rules.emplace_back(j,a,b);}}
vector<vector<Rule>>V0(H),V1(H),V2(H);
for(int i=0;i<H;++i)for(auto [k,a,b]:K0[i].rules){V0[i].emplace_back(k,a,b);V1[i].emplace_back(k==r?r+1:k,a==r?r+1:a,b==r?r+1:b);V2[i].emplace_back(k==r?r+2:k,a==r?r+2:a,b==r?r+2:b);}
vector<Rule>none;
auto pass=[&](B work,const vector<Rule>&A,const vector<Rule>&D,const vector<Rule>&E,vector<array<int,3>>*cert=nullptr){B S=I;for(;;){B W=S;
 auto scan=[&](const vector<Rule>&T){for(const auto&t:T)if(!(t.dst&S)&&(t.dst&work)&&((t.src&S)==t.src)){S|=t.dst;if(cert)cert->push_back({t.j,t.a,t.b});}};
 scan(R);scan(A);scan(D);scan(E);if((S&target)==target)return true;if(S==W)return false;}};
vector<int>tried0(H,0);set<pair<int,int>>todo;int policy=argc>1?atoi(argv[1]):1; vector<array<int,3>> seedpairs;
for(int h=0;h<H;++h)for(auto i:del)if(pass((N|C0)^(B(1)<<i),V0[h],none,none))++tried0[h];
long long c0=0;for(int h=0;h<H;++h)c0+=(tried0[h]>0);
for(int a=0;a<H;++a){if(policy&&tried0[a]==0)continue;for(int b=0;b<H;++b){if(a==b)continue;if(policy==2&&tried0[b]==0)continue;todo.emplace(min(a,b),max(a,b));}}
cout<<"candidates "<<H<<" single "<<c0<<" pairs "<<todo.size()<<" del "<<del.size()<<endl;
long long tested=0,checked=0;map<int,long long>ct;vector<Rule>extra;vector<int>E;
for(auto [a,b]:todo){extra.clear();for(int s=-1;s<=1;s+=2){auto K=calc(K0[a].v,K0[b].v,s);auto x=U.find(K);if(x==U.end())continue;int j=x->second;extra.emplace_back(j,r,r+1);extra.emplace_back(r,j,r+1);extra.emplace_back(r+1,j,r);}
 if(prop(K0[a].v,K0[b].v)){extra.emplace_back(r,r+1,-1);extra.emplace_back(r+1,r,-1);}
 E.clear();for(int j:del){++checked;if(pass((N|C0|C1)^(B(1)<<j),V0[a],V1[b],extra))E.push_back(j);}
 ++ct[E.size()];++tested; if(E.size()>=4)seedpairs.push_back({(int)E.size(),a,b});
 for(int u=0;u<(int)E.size();++u)for(int v=u+1;v<(int)E.size();++v)for(int w=v+1;w<(int)E.size();++w){
    B X=(N|C0|C1)^((B(1)<<E[u])|(B(1)<<E[v])|(B(1)<<E[w]));vector<array<int,3>> cert;
    if(pass(X,V0[a],V1[b],extra,&cert)){cout<<"FOUND "<<a<<" "<<b<<" "<<E[u]<<" "<<E[v]<<" "<<E[w]<<endl;for(auto q:cert)cout<<"RULE "<<q[0]<<" "<<q[1]<<" "<<q[2]<<std::endl;return 0;}
 }
 if(tested%100000==0)cout<<"progress "<<tested<<" "<<checked<<endl;
}
cout<<"NONE "<<tested<<" "<<checked<<" HIST";for(auto [j,k]:ct)cout<<" "<<j<<":"<<k;cout<<endl;
 if(policy!=3)return 0;
 sort(seedpairs.rbegin(),seedpairs.rend());
 if(seedpairs.size()>60)seedpairs.resize(60);
 auto join=[&](int a,int b,int x,int y,vector<Rule>&Z){
   for(int s=-1;s<=1;s+=2){auto K=calc(K0[a].v,K0[b].v,s);auto i=U.find(K);if(i==U.end())continue;int j=i->second;Z.emplace_back(j,x,y);Z.emplace_back(x,j,y);Z.emplace_back(y,j,x);}
   if(prop(K0[a].v,K0[b].v)){Z.emplace_back(x,y,-1);Z.emplace_back(y,x,-1);}
 };
 B C2=B(1)<<(r+2),TT=N|C0|C1|C2;long long tri=0,tt=0;map<int,long long>ct3;
 for(auto [good,a,b]:seedpairs){
   vector<Rule>X;join(a,b,r,r+1,X);
   for(int d=0;d<H;++d)if(d!=a&&d!=b){
      vector<Rule>Z=X;Z.insert(Z.end(),V2[d].begin(),V2[d].end());join(a,d,r,r+2,Z);join(b,d,r+1,r+2,Z);
      E.clear();for(auto j:del){++tt;if(pass(TT^(B(1)<<j),V0[a],V1[b],Z))E.push_back(j);}
      ++ct3[E.size()];++tri;
      for(int u=0;u<(int)E.size();++u)for(int v=u+1;v<(int)E.size();++v)for(int w=v+1;w<(int)E.size();++w)for(int x=w+1;x<(int)E.size();++x){
         B A=TT^((B(1)<<E[u])|(B(1)<<E[v])|(B(1)<<E[w])|(B(1)<<E[x]));vector<array<int,3>>cert;
         if(pass(A,V0[a],V1[b],Z,&cert)){cout<<"FOUND3 "<<a<<" "<<b<<" "<<d<<" "<<E[u]<<" "<<E[v]<<" "<<E[w]<<" "<<E[x]<<endl;for(auto q:cert)cout<<"RULE "<<q[0]<<" "<<q[1]<<" "<<q[2]<<std::endl;return 0;}
      }
   }
   cout<<"three progress "<<good<<" "<<a<<" "<<b<<" "<<tri<<endl;
 }
 cout<<"NONE3 "<<tri<<" "<<tt<<" HIST";for(auto [j,k]:ct3)cout<<" "<<j<<":"<<k;cout<<endl;
}
