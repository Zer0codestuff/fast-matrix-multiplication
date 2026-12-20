from pathlib import Path
x=Path('F508_orly74_integer_plus_walk.cpp').read_text()
pos=x.index('bool ok(')
x=x[:pos]+r'''
struct B2{std::array<uint64_t,12> z{};};
bool full_mod2(const std::vector<P>&A,int p,int q){
 int D=d[p]*d[q],nb=(D+63)/64;std::array<B2,768>T{};
 for(const auto&Ai:A){B2 L;
  for(int x=0;x<d[p];++x)if(Ai.z[p].u[x]&1)for(int y=0;y<d[q];++y)if(Ai.z[q].u[y]&1) {
   int s=x*d[q]+y;L.z[s/64]^=uint64_t(1)<<(s%64);}
  bool inserted=false;
  for(int g=nb-1;g>=0&&!inserted;--g)while(L.z[g]){
   int s=63-__builtin_clzll(L.z[g])+64*g;if(!T[s].z[g]){T[s]=L;inserted=true;break;}
   for(int u=0;u<=g;++u)L.z[u]^=T[s].z[u];
  }
  if(!inserted)return false;
 }
 return true;
}
long long tested=0,pased=0,rels=0;
bool probe(std::vector<P>&A,int k,int bound,const std::string&dest){
 int p=(k+1)%3,q=(k+2)%3,D=d[p]*d[q],N=A.size();++tested;
 if(full_mod2(A,p,q))return false;++pased;
 constexpr int P0=257;
 static std::array<int,257> inv{};if(!inv[1]){inv[1]=1;for(int z=2;z<P0;++z)inv[z]=P0-((P0/z)*inv[P0%z])%P0;}
 std::vector<int> piv(D,-1);std::vector<std::vector<int>> M,Y;
 for(int i=0;i<N;++i){std::vector<int> u(D),v(N);v[i]=1;
  for(int a=0;a<d[p];++a)for(int b=0;b<d[q];++b)u[a*d[q]+b]=(P0+A[i].z[p].u[a]*A[i].z[q].u[b])%P0;
  bool done=false;
  for(int t=0;t<D;++t)if(u[t]){
   int j=piv[t],v0=u[t];if(j<0){int w=inv[v0];for(int h=t;h<D;++h)u[h]=u[h]*w%P0;for(int h=0;h<=i;++h)v[h]=v[h]*w%P0;piv[t]=M.size();M.push_back(u);Y.push_back(v);done=true;break;}
   for(int h=t;h<D;++h)if(M[j][h])u[h]=(u[h]+P0*P0-v0*M[j][h])%P0;
   for(int h=0;h<=i;++h)if(Y[j][h])v[h]=(v[h]+P0*P0-v0*Y[j][h])%P0;
  }
  if(done)continue;
  for(int e=1;e<=10;++e){std::vector<int> s(N);for(int j=0;j<=i;++j){int w=(e*v[j])%P0;s[j]=(w<=P0/2?w:w-P0);}if(s[i]!=e)continue;
   if(std::any_of(s.begin(),s.end(),[](int c){return std::abs(c)>30;}))continue;
   std::vector<int> B(D);for(int j=0;j<=i;++j)if(s[j])for(int a=0;a<d[p];++a)if(A[j].z[p].u[a])for(int b=0;b<d[q];++b)B[a*d[q]+b]+=s[j]*A[j].z[p].u[a]*A[j].z[q].u[b];
   if(std::any_of(B.begin(),B.end(),[](int a){return a;}))continue;
   ++rels;
   if(N<=74){std::ofstream f(dest+"-dependence.txt");f<<N<<' '<<k<<' '<<i<<'\n';for(auto a:s)f<<a<<' ';f<<'\n';for(auto&t:A){for(int l=0;l<3;++l)for(int h=0;h<d[l];++h)f<<t.x[l][h]<<' ';f<<'\n';}std::cerr<<"verified rational dyad dependency at "<<N<<" sectors tested "<<tested<<'\n';std::exit(42);}
   std::vector<P> U;
   for(int j=0;j<N;++j)if(j!=i){
    T z=A[j].x;if(s[j]){int K=A[j].z[p].g*A[j].z[q].g,K0=A[i].z[p].g*A[i].z[q].g;
     z[p]=A[j].z[p].u;z[q]=A[j].z[q].u;
     for(int h=0;h<d[k];++h){int w=e*K*z[k][h]-s[j]*K0*A[i].x[k][h];if(w%e||std::abs(w/e)>bound)goto try_later;z[k][h]=w/e;}}
    P t(z);if(active(t))U.push_back(t);
   }
   A=U;cleanup(A,bound);return true;
   try_later:;
  }
 }
 return false;
}
''' +x[pos:]
x=x.replace('++visits[r];if(z%span', '''++visits[r];if(z%29==0){int k=ri(3);bool got=false;for(int j=0;j<3&&!got;++j)got=probe(v,(k+j)%3,bound,argv[7]);if(got)continue;}
  if(z%span''')
x=x.replace('<<" visits";','<<" dyad_tests "<<tested<<" mod2_pass "<<pased<<" exact_rels "<<rels<<" visits";')
Path('F509_orly74_exact_dyad_plus_walk.cpp').write_text(x)
