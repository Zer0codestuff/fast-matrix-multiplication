"""Generate the rank-defect strengthened exact search from A2043."""
from pathlib import Path
src=Path('fmm_a2043_KW_exact_weighted_matroid_branch.cc').read_text()
a=src.index('int recurse(')
r=r'''int rank_cap(const vector<Group>&G,const vector<char>&ignore){
 int maxw=0,all=0,gcap=0;
 for(int i=0;i<int(G.size());i++)if(!ignore[i]){
  gcap+=G[i].cap;
  for(auto p:G[i].R){all+=p.w;maxw=max(maxw,p.w);}
 }
 int cost=0;
 for(int minw=1;minw<=maxw;minw++){
  array<K,32>E{};array<__uint128_t,96>F{};int nK=0,nF=0;
  for(int i=0;i<int(G.size());i++)if(!ignore[i])for(Row p:G[i].R)if(p.w>=minw){
   K x=p.k;
   while(x){int j=31-__builtin_clz(x);if(!E[j]){E[j]=x;++nK;break;}x^=E[j];}
   __uint128_t y=(__uint128_t(p.y)<<32)|p.k;
   while(y){
    U u=y>>64;int j=u?127-__builtin_clzll(u):63-__builtin_clzll(U(y));
    if(!F[j]){F[j]=y;++nF;break;}y^=F[j];
   }
  }
  cost+=nF-nK;
 }
 return min(gcap,all-cost);
}
'''
s=src[:a]+r+src[a:]
s=s.replace(' for(auto &g:G)upper+=g.cap;',''' int zero=0;
 for(auto &g:G)for(auto p:g.R)if(!p.y)zero+=p.w;
 if(zero+gain>=target){witness=P;return 2;}
 for(auto &g:G)upper+=g.cap;''')
s=s.replace(' vector<char> mark(G.size());',''' vector<char> mark(G.size());
 int max_rank=rank_cap(G,mark);
 if(gain+max_rank<target){++pruned;return 0;}
 int cut_cost=0;''')
s=s.replace('upper-=c.deficit;mark[c.a]','upper-=c.deficit;cut_cost+=G[c.a].cap+G[c.b].cap+G[c.c].cap-c.deficit;mark[c.a]')
s=s.replace(' if(nodes==1)root_bound=gain+upper;',''' upper=min({upper,max_rank,cut_cost+rank_cap(G,mark)});
 if(nodes==1)root_bound=gain+upper;''')
s=s.replace(' if(gain+upper<target||gain+upper+0 < target)return 0;','')
Path('fmm_a2044_KW_weighted_rank_defect.cc').open('x').write(s)
P=Path('fmm_a2043_KW_exact_weighted_matroid_branch.py').read_text().replace('fmm_a2043_KW_exact_weighted_matroid_branch','fmm_a2044_KW_weighted_rank_defect').replace('FMM-A2043-KW-','FMM-A2044-KW-').replace('1500000,45000','9000000,60000')
Path('fmm_a2044_KW_weighted_rank_defect_run.py').open('x').write(P)
