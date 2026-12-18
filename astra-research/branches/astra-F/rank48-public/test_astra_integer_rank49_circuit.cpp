#include "astra_integer_rank49_circuit.hpp"
#include <cassert>
#include <random>
#include <iostream>
using I=long long;
struct Block {
 std::array<I,4> v{};
 friend Block operator+(const Block&a,const Block&b){Block r;for(int i=0;i<4;i++)r.v[i]=a.v[i]+b.v[i];return r;}
 friend Block operator-(const Block&a,const Block&b){Block r;for(int i=0;i<4;i++)r.v[i]=a.v[i]-b.v[i];return r;}
 friend Block operator-(const Block&a){return Block{}-a;}
 friend Block operator*(const Block&a,const Block&b){Block r;for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<2;k++)r.v[2*i+j]+=a.v[2*i+k]*b.v[2*k+j];return r;}
 bool operator==(const Block&x)const{return v==x.v;}
};
template<class T>std::array<T,16> naive(const std::array<T,16>&a,const std::array<T,16>&b){
 std::array<T,16>r{};for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++)r[4*i+j]=r[4*i+j]+a[4*i+k]*b[4*k+j];return r;
}
int main(){
 std::mt19937 g(730187);
 for(int i=0;i<1000;i++){
  std::array<I,16>a,b;
  for(I&x:a)x=int(g()%2001)-1000;for(I&x:b)x=int(g()%2001)-1000;
  assert(astra_f::multiply_4x4(a,b)==naive(a,b));
 }
 for(int i=0;i<1000;i++){
  std::array<Block,16>a,b;
  for(auto&x:a)for(I&v:x.v)v=int(g()%41)-20;for(auto&x:b)for(I&v:x.v)v=int(g()%41)-20;
  assert(astra_f::multiply_4x4(a,b)==naive(a,b));
 }
 std::cout<<"1000 scalar + 1000 noncommutative block tests passed\n";
}
