#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
using U=uint64_t;
int rows,cols,d;U examined=0,wins=0;std::vector<U>NZ,unit;std::vector<std::vector<int>>G;
void rec(int i,int h,U x){
 if(!h){
   ++examined;U w=0;std::array<int,63>r{};
   for(int j=0;j<rows;j++){U z=x&NZ[j];if(z&&(z&(z-1))==0&&(z&unit[j])){w|=z;r[__builtin_ctzll(z)]=j;}}
   if(w!=x)return;++wins;
   for(U y=x;y;y&=y-1){int k=__builtin_ctzll(y);int j=r[k];std::cout<<k<<" "<<j<<" "<<G[j][k]<<" ";}std::cout<<"\n";return;
 }
 for(int j=i;j+h<=cols;j++)rec(j+1,h-1,x|(U(1)<<j));
}
int main(){
 std::cin>>rows>>cols>>d;if(cols>63||d>cols)return 2;G.resize(rows);NZ.resize(rows);unit.resize(rows);
 for(int i=0;i<rows;i++){G[i].resize(cols);for(int j=0;j<cols;j++){int x;std::cin>>x;G[i][j]=x;if(x)NZ[i]|=U(1)<<j;if(x==1||x==-1)unit[i]|=U(1)<<j;}}
 rec(0,d,0);std::cout<<"summary "<<examined<<" "<<wins<<"\n";
}
