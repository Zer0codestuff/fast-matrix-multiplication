from pathlib import Path
src=Path('F510_orly74_public_center_reservoir.cpp').read_text()
src=src[:src.index('int main(')]
src+=r'''
int main(int argc,char**argv){
 assert(argc==6);std::ifstream fs(argv[1]);int n;fs>>n;std::vector<std::vector<P>>pool;
 for(int s=0;s<n;++s){int r;fs>>r;std::vector<P>v;for(int i=0;i<r;++i){T z{};for(int k=0;k<3;++k)for(int h=0;h<d[k];++h)fs>>z[k][h];v.emplace_back(z);}assert(ok(v));pool.push_back(v);}
 int sid=atoi(argv[2]),bound=atoi(argv[3]),phase=atoi(argv[4]);auto A=pool.at(sid);int r=A.size(),best=r;
 std::unordered_set<uint64_t> seen;long long built=0,accepted=0,zt=0;
 auto offer=[&](std::vector<P> v){
   ++built;
   if(!seen.insert(sig(v)).second)return;
   ++accepted;
   for(bool changed=true;changed;){changed=false;for(int k=0;k<3&&!changed;++k)changed=probe(v,k,bound,argv[5]);}
   if(int(v.size())<best){assert(ok(v));best=int(v.size());std::cerr<<"found "<<built<<" rank "<<best<<'\n';
    std::ofstream out(std::string(argv[5])+"-"+std::to_string(best)+".txt");out<<best<<'\n';
    for(auto&t:v){for(int k=0;k<3;++k)for(int i=0;i<d[k];++i)out<<t.x[k][i]<<' ';out<<'\n';}
    if(best<=73)std::exit(41);
   }
 };
 for(int i=0;i<r;++i){
  for(int j=0;j<r;++j)if(i!=j)for(int k=0;k<3;++k)if(!eq(A[i],A[j],k))for(int split:{-1,1}){
    T a=A[i].x,w=a;w[k]=A[j].z[k].u;mul(w[k],split,d[k]);add(a[k],w[k],-1,d[k]);P orig(a),extra(w);
    if(!allowed(orig,bound)||!active(orig))continue;
    for(int dir:{0,1})for(int l=0;l<3;++l)if(l!=k)for(int shear:{-1,1}){
      P c=extra,b=A[j];if(dir==0?!flip(c,b,k,l,shear,bound):!flip(b,c,k,l,shear,bound))continue;
      auto v=A;v[i]=orig;v[j]=b;v.push_back(c);cleanup(v,bound);offer(v);
      if(phase<=1)continue;
      int N=v.size();
      // Additional positive/negative elementary flip on any common-factor pair
      // involving at least one of the slots touched, including cleanup permutations.
      for(int a0=1;a0<N;++a0)for(int b0=0;b0<a0;++b0)if(a0==i||a0==j||a0>=r||b0==i||b0==j||b0>=r)
       for(int kk=0;kk<3;++kk)if(eq(v[a0],v[b0],kk))for(int ll=0;ll<3;++ll)if(kk!=ll)for(int s:{-1,1}){
        auto v1=v;if(flip(v1[a0],v1[b0],kk,ll,s,bound)){cleanup(v1,bound);offer(v1);++zt;}
       }
    }
  }
  if(i%8==0)std::cerr<<"slot "<<i<<" best "<<best<<" built "<<built<<" unique "<<accepted<<" extra "<<zt<<" exact "<<rels<<'\n';
 }
 std::cerr<<"complete "<<sid<<' '<<phase<<" best "<<best<<" built "<<built<<" unique "<<accepted<<" extra "<<zt<<" dyad_tests "<<tested<<" mod2_pass "<<pased<<" exact_rels "<<rels<<'\n';
}
'''
Path('F517_one_plus_neighbourhood.cpp').write_text(src)
