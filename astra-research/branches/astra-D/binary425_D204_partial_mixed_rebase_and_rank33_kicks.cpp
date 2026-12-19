#define D199_LIBRARY
#include "binary425_D199_prepared_one_color_block_bridge.cpp"
void rebase(Alg&T,const vector<int>&I,int h,mt19937&rnd){
 int d=I.size();assert(d>=2&&d<=6);
 int i=(h+1)%3,j=(h+2)%3;
 vector<U> G;set<U>Z{0};
 while(int(G.size())<d){
   U v=rnd()%((1u<<d)-1)+1;if(Z.count(v))continue;
   G.push_back(v);vector<U>C(Z.begin(),Z.end());for(U u:C)Z.insert(u^v);
 }
 vector<U>inv(1u<<d);
 for(U a=0;a<(1u<<d);a++){U v=0;for(U u=a;u;u&=u-1)v^=G[low(u)];inv[v]=a;}
 Alg N;
 for(int k=0;k<d;k++){
   ::T t{};t[h]=T[I[k]][h];
   for(U q=G[k];q;q&=q-1)t[i]^=T[I[low(q)]][i];
   for(int a=0;a<d;a++)if((inv[1u<<a]>>k)&1)t[j]^=T[I[a]][j];
   N.push_back(t);
 }
 for(int k=0;k<d;k++)T[I[k]]=N[k];
 tidy(T);
}
bool step0(Alg&T,mt19937&rnd){
 vector<pair<int,vector<int>>>V;
 for(int h=0;h<3;h++){
   map<U,vector<int>>G;for(int a=0;a<int(T.size());a++)G[T[a][h]].push_back(a);
   for(auto [b,I]:G)if(I.size()>=2&&I.size()<=6)V.emplace_back(h,I);
 }
 if(V.empty())return false;
 auto [h,I]=V[rnd()%V.size()];rebase(T,I,h,rnd);return true;
}
void split(Alg&A,mt19937&rnd){
 int h=rnd()%3,i=rnd()%A.size(),d=D[h]-(h==1);
 T b=A[i];U v;
 do{v=rnd()%((1u<<d)-1)+1;}while(v==b[h]);
 b[h]^=v;A[i][h]=v;A.push_back(b);
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);int n=0,id=0,M=stoi(argv[1]),steps=stoi(argv[2]),seed=stoi(argv[3]);
 string l;vector<Alg>S;
 while(getline(cin,l)){
   if(!l.starts_with("PARTIAL "))continue;
   istringstream L0(l);string q;int seed,v,c,r;L0>>q>>seed>>v>>c>>r;assert(r==32);
   Alg T(32);for(auto&t:T){assert(getline(cin,l));istringstream I(l);I>>t[0]>>t[1]>>t[2];assert(I);}
   S.push_back(T);
 }
 vector<int>I(S.size());for(int j=0;j<int(S.size());j++)I[j]=j;
 mt19937 rnd(seed);shuffle(I.begin(),I.end(),rnd);
 uint64_t checked=0,eligible=0,kick=0,smaller=0,distinct=0,caps=0;
 for(int i=0;i<min(M,int(I.size()));i++){
    auto A=S[I[i]],B=A,last=A;assert(exact_partial(A));
    unordered_set< ::B>Seen;
    int high=0;
    for(int s=0;s<steps;s++){
       if(s%256==0){B=A;high=0;}
       if(B.size()<=32)last=B;
       bool low=B.size()<32;
       if(!low&&B.size()==32&&(rnd()%25==0)){split(B,rnd);high=0;++kick;}
       else if(!step0(B,rnd)){if(B.size()<=32){split(B,rnd);high=0;++kick;}else B=last;}
       if(B.size()>32){if(++high>=35)B=last;continue;}
       if(!Seen.insert(scheme_hash(B)).second)continue;
       ++distinct;
       if(B.size()<32){++smaller;Alg O;if(lift_missing(B,O)){
           cout<<"SUCCESS "<<I[i]<<' '<<s<<" rank "<<O.size()<<endl;for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;}}
       ++checked;
       if(!union_gate(B))continue;
       ++eligible;
       Alg O;int d=0,g=0;uint64_t nodes=0;bool cap=false;
       if(group_lift(B,O,50000,nodes,cap,d,g)){
           cout<<"SUCCESS "<<I[i]<<' '<<s<<" rank "<<O.size()<<endl;for(auto t:O)cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';return 0;}
       caps+=cap;
    }
    if(i%50==49)cout<<"progress "<<i<<" states "<<distinct<<" checked "<<checked<<" eligible "<<eligible<<" kicks "<<kick<<" lower "<<smaller<<" caps "<<caps<<endl;
 }
 cout<<"SUMMARY states "<<distinct<<" checked "<<checked<<" eligible "<<eligible<<" kicks "<<kick<<" lower "<<smaller<<" caps "<<caps<<endl;
}
