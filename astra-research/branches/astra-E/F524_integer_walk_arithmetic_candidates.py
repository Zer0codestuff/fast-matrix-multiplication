from pathlib import Path
src=Path('F510_orly74_public_center_reservoir.cpp').read_text()
i=src.index('int main(')
src=src[:i]+'''std::array<int,4> cost0(const std::vector<P>&A){
 std::array<int,4>s{};int bad=0,ns=0,nz=0,cost=0;
 for(int k=0;k<3;++k){std::unordered_set<uint64_t> seen;
  for(auto&t:A){auto g=t.z[k].g;ns+=std::abs(g)>1;
   if(!seen.insert(t.z[k].h).second)continue;
   int n=0;for(int j=0;j<d[k];++j){n+=t.z[k].u[j]!=0;bad+=std::abs(t.z[k].u[j])>1;}
   cost+=n-1;nz+=n;
  }
 }
 return {cost+ns+bad,cost,ns+bad,nz};
}
void dump(const std::vector<P>&A,std::ostream&out){
 for(auto&t:A){for(int k=0;k<3;++k)for(int i=0;i<d[k];++i)out<<t.x[k][i]<<' ';out<<'\\n';}
}
'''+src[i:]
src=src.replace('long long saved[2]={};int prev=-1;', '''long long saved[2]={};int prev=-1;std::unordered_set<uint64_t> seen_cost;
 std::vector<std::pair<std::array<int,4>,std::vector<P>>> arith;
 auto offer=[&](const std::vector<P>&p){auto c=cost0(p);if(!arith.empty()&&arith.size()>=256&&c>=arith.back().first)return;
   if(!seen_cost.insert(sig(p)).second)return;arith.push_back({c,p});std::stable_sort(arith.begin(),arith.end(),[](auto&a,auto&b){return a.first<b.first;});if(arith.size()>256)arith.pop_back();
 };
 for(auto&p:pool)if(p.size()==74)offer(p);
 ''')
src=src.replace('++visits[r];prev=r;', 'if(r==74&&(r<prev||z%13==0))offer(v);++visits[r];prev=r;')
src=src.replace('if(z%25000==0)std::cerr', '''if(z%25000==0){
   std::ofstream out(std::string(argv[7])+"-candidate-bank.txt");
   out<<arith.size()<<'\\n'; for(auto &[c,p]:arith){for(int a:c)out<<a<<' ';out<<'\\n';dump(p,out);}
   std::cerr<<"best arithmetic proxy "<<arith[0].first[0]<<" / kept "<<arith.size()<<'\\n';
  }
  if(z%25000==0)std::cerr''')
Path('F524_integer_walk_arithmetic_candidates.cpp').write_text(src)
