#define D232_LIBRARY
#include "binary425_D232_all_three_legs_oblique_rank_screen.cpp"
int innerA(U a){U x=0,y=0;for(int i=0;i<4;i++){x|=((a>>(2*i))&1)<<i;y|=((a>>(2*i+1))&1)<<i;}if(x&&y&&x!=y)return 0;return (!!x)|((!!y)<<1);}
int innerB(U b){U x=b&31,y=b>>5;if(x&&y&&x!=y)return 0;return (!!x)|((!!y)<<1);}
int main(){
 ios::sync_with_stdio(false);int n=0;string l;map<array<int,4>,uint64_t>C;map<array<int,4>,Alg> pick;
 while(getline(cin,l)){
   if(!l.starts_with("NEUTRAL "))continue;
   Alg T(33);for(auto&t:T){assert(getline(cin,l));istringstream I(l);U a,b,c;I>>a>>b>>c;assert(I);t={transpose_word(a,2,4),transpose_word(c,5,2),transpose_word(b,4,5)};}
   assert(replay(T));int a=0,b=0,w=0,x=0;
   for(auto t:T){int i=innerA(t[0]),j=innerB(t[1]);a+=!i;b+=!j;w+=!i&&!j;x+=i&&j&&__builtin_parity(i&j);}
   array<int,4>K{a,b,w,x};C[K]++;pick.emplace(K,T);++n;
 }
 cout<<"n "<<n<<endl;
 map<int,int>D;
 for(auto [k,v]:C){D[k[0]+k[1]]+=v;cout<<"case "<<k[0]<<' '<<k[1]<<' '<<k[2]<<' '<<k[3]<<' '<<v<<'\n';}
 for(auto [k,v]:D)cout<<"combined "<<k<<' '<<v<<'\n';
 for(auto [k,v]:C)if(k[0]+k[1]<=D.begin()->first+2){cout<<"EXACT "<<k[0]<<' '<<k[1]<<' '<<k[2]<<' '<<k[3]<<' '<<v<<'\n';for(auto t:pick[k])cout<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';}
}
