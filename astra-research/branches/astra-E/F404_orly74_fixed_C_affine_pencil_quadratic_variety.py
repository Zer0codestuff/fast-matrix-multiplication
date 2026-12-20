"""Exact affine-tangent pencil constraints and maximal known direction zero-polar cliques."""
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
from flint import fmpq,fmpq_mat,nmod_mat,fmpq_mpoly_ctx
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run():
  tt=time.perf_counter();J=json.loads((p/'F331-ORLY74-FIXED-LEG-TANGENT-2-p65521.json').read_text())
  K=json.loads((p/'F341-ORLY74-C-FIXED-EXACT-RATIONAL-PENCILS-menu1.json').read_text())
  q,T=get(J['stock']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
  P=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B)
  I=ys(P.transpose());PI=rows(P,I).inv();D=sorted(set(range(a*c))-set(I));PD=rows(P,D)
  first=[next(i for i,w in enumerate(U)if w)for U in A];ids0=[(t,j,i)for t in range(n)for j,k in ((0,a),(1,b))for i in range(k)if j or i!=first[t]]
  A1=[]
  for k in K['complement']:
     U=fmpq_mat(n,a)
     for i,w in J['exact_tangent'][k]:
       u,j,t=ids0[i]
       if j==0:U[u,t]=w
     A1.append(U)
  def ctl(W):
      U=fmpq_mat([[W[g,i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))])
      M=PI*rows(U,I);E=rows(U,D)-PD*M
      assert not any((E*B0).entries())
      return E,M*B0
  W=[ctl(U)for U in A1];r=len(W);assert r==15
  ps=list(combinations_with_replacement(range(r),2));Z=[]
  for i,j in ps:
      E,M=W[i];F,N=W[j];G=E*N
      if i!=j:G+=F*M
      Z.append(G.entries())
  A2=fmpq_mat(Z).transpose();ic=ys(A2.transpose());Md=rows(A2,ic);assert Md.rank()==A2.rank()
  F=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(r)))
  Q=[F.from_dict({tuple(int(i==k)+int(j==k)for k in range(r)):w for (i,j),w in zip(ps,U,strict=True)if w})for U in Md.tolist()]
  R=[];factors=[];pows=Counter()
  for f in Q:
      s=f.factor()[1];pows[tuple(sorted(int(g.total_degree())for g,e in s))]+=1
      factors.append([str(h)for h,e in s])
  print('quadratic row basis rank',len(ic),'split counts',pows,time.perf_counter()-tt,flush=True)
  W0=[fmpq_mat([list(map(fmpq,U))for U in R['linear_A']])for R in K['records']]
  L=[ctl(U)for U in W0];n0=len(L);edges=[[False]*n0 for _ in range(n0)]
  for i,j in combinations(range(n0),2):
     E,M=L[i];F,N=L[j];T=E*N+F*M;edges[i][j]=edges[j][i]=not any(T.entries())
  dims=[]
  def dfs(C,U):
    if not U:
       if C:
          X=fmpq_mat([W0[i].entries()for i in C]);I=ys(X.transpose())
          dims.append([len(I),C,[C[i]for i in I]])
       return
    for i in U:
       dfs(C+[i],[j for j in U if j>i and edges[i][j]])
  dfs([],list(range(n0)))
  dims.sort(reverse=True);sens=Counter(x[0]for x in dims)
  O=dict(source='2x6x8_m74_Q_F135-Orly.txt.gz',known_tangent_slots=K['complement'],exact_rank_quadratic=len(ic),equations=list(map(str,Q)),factorization=factors,frequency_types=[(k,v)for k,v in pows.items()],
         compatible_pairs=sum(sum(x)for x in edges)//2,independent_endpoints=sens,large_cliques=[d for d in dims if d[0]>=4],seconds=time.perf_counter()-tt,scope='Quadratic restrictions of an exactly affine A parametrization with fixed C, not a second-order obstruction for nonlinear A. Large cliques only catalogued from the 16 known exact pure directions; no universal affine dimension classification.')
  (p/'F404-ORLY74-FIXED-C-AFFINE-QUADRATIC-VARIETY.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
  print({k:v if k not in ('equations','factorization','large_cliques')else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run()
