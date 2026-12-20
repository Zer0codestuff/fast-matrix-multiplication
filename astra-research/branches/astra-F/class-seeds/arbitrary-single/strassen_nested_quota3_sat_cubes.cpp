#include <cryptominisat5/cryptominisat.h>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace CMSat;
int main(int argc,char**argv){
 if(argc<5||argc>6)return 1;
 std::ifstream I(argv[1]);std::string line,tag;
 SATSolver S;S.set_num_threads(1);S.set_verbosity(0);
 unsigned n=0;uint64_t totalCNF=0,totalXOR=0;
 while(std::getline(I,line)){
  if(line.empty()||line[0]=='c')continue;
  if(line[0]=='p'){
   std::istringstream V(line);uint64_t c;V>>tag>>tag>>n>>c;S.new_vars(n);continue;
  }
  bool parity=line[0]=='x';
  std::istringstream V(parity?line.substr(1):line);
  std::vector<Lit> C;std::vector<uint32_t> X;bool rhs=true;
  for(int x;V>>x&&x;){
   unsigned z=std::abs(x)-1;if(z>=n)return 3;
   if(parity){X.push_back(z);rhs^=x<0;}
   else C.push_back(Lit(z,x<0));
  }
  if(parity){++totalXOR;S.add_xor_clause(X,rhs);}
  else {++totalCNF;S.add_clause(C);}
 }
 const uint64_t conflicts=std::stoull(argv[3]);
 const double wall=std::stod(argv[4]);
 std::ifstream C(argv[2]);std::vector<unsigned> cubes;
 for(unsigned x;C>>x;)cubes.push_back(x);
 if(cubes.empty())return 4;
 std::vector<unsigned> unresolved;
 auto now=[](){return std::chrono::steady_clock::now();};
 const auto start=now();unsigned nfalse=0,nunknown=0,steps=0;
 std::cerr<<"variables "<<n<<" clauses "<<totalCNF<<" xors "<<totalXOR<<" covering cubes "<<cubes.size()<<'\n';
 for(unsigned x:cubes){
  if(x==0||x>n)return 5;
  if(std::chrono::duration<double>(now()-start).count()>wall){unresolved.push_back(x);++nunknown;continue;}
  S.set_max_confl(conflicts);
  S.set_max_time(3.0);
  std::vector<Lit> assum{Lit(x-1,false)};
  const auto status=S.solve(&assum);++steps;
  if(status==l_True){
   std::cout<<"s SATISFIABLE\nv ";
   auto M=S.get_model();
   for(unsigned j=0;j<M.size();j++)if(M[j]!=l_Undef)std::cout<<(M[j]==l_True?int(j+1):-int(j+1))<<' ';
   std::cout<<"0\n";
   std::cerr<<"found after "<<steps<<" cubes\n";return 0;
  }
  if(status==l_False){++nfalse;S.add_clause({Lit(x-1,true)});std::cout<<"closed "<<x<<'\n';}
  else {++nunknown;unresolved.push_back(x);}
  if((steps&63)==0)std::cerr<<"tested "<<steps<<" false "<<nfalse<<" unknown "<<nunknown<<'\n';
 }
 if(argc==6){std::ofstream O(argv[5]);for(auto u:unresolved)O<<u<<'\n';}
 std::cerr<<"tested "<<steps<<" false "<<nfalse<<" unknown "<<nunknown<<'\n';
 std::cout<<(nunknown?"s UNKNOWN\n":"s UNSATISFIABLE\n");
}
