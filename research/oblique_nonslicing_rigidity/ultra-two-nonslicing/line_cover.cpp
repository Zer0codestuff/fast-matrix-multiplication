// Lower bounds for *arbitrary* proper coordinate-box partitions with fixed costs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
using namespace std;using ll=int64_t;constexpr int M=65;constexpr ll F=1000000000, INF=10000000000000;
int R[M][M][M]{};ll price[M][M][M]{},lb[M][M][M]{};
int main(int argc,char**argv){if(argc!=2)return 2;ifstream f(argv[1]);int a,b,c,r,id;while(f>>a>>b>>c>>r>>id){array<int,3>s{a,b,c};do{R[s[0]][s[1]][s[2]]=r;}while(next_permutation(s.begin(),s.end()));}
for(a=1;a<M;a++)for(b=0;b<M;b++)for(c=0;c<M;c++)price[a][b][c]=(b&&c)?min({F*R[a][b][c]/(b*c),price[a][b-1][c],price[a][b][c-1]}):INF;
for(b=1;b<M;b++)for(c=1;c<M;c++){ll dp[M]{};for(a=1;a<M;a++){ll split=INF;for(int u=1;u<=a/2;u++)split=min(split,dp[u]+dp[a-u]);const ll l=min({split,price[a][b-1][c],price[a][b][c-1]});lb[a][b][c]=(l==INF)?1000000000:(l*b*c+F-1)/F;dp[a]=min(split,price[a][b][c]);}}
cout<<"m\tn\tp\treference\tvolume_lb\tline_x\tline_y\tline_z\n";int total=0,C0=0,C1=0;ll den[M][M][M]{};for(a=0;a<M;a++)for(b=0;b<M;b++)for(c=0;c<M;c++){if(!a||!b||!c){den[a][b][c]=INF;continue;}ll prev=min({den[a-1][b][c],den[a][b-1][c],den[a][b][c-1]});den[a][b][c]=min(prev,F*R[a][b][c]/(a*b*c));if(a>b||b>c||a*b*c==1)continue;int vol=int((prev*a*b*c+F-1)/F);ll x=lb[a][b][c],y=lb[b][a][c],z=lb[c][a][b];total++;C0+=vol>=R[a][b][c];C1+=max({x,y,z})>=R[a][b][c];cout<<a<<'\t'<<b<<'\t'<<c<<'\t'<<R[a][b][c]<<'\t'<<vol<<'\t'<<x<<'\t'<<y<<'\t'<<z<<'\n';}cerr<<total<<" proper targets; "<<C0<<" volume, "<<C1<<" line bounds certify\n";return !f.eof();}
