"""Exact naive addition counts of full composed shemes, without writing all factor tapes."""
from pathlib import Path
from itertools import product
from functools import lru_cache as memo
from fractions import Fraction as F
import json,sys
from audit_D43_materialize_dyadic_6d_witness import outer_mats,leaf

def run(goal):
 J=json.loads(Path('audit_D41_retarget_unbalanced_expanded_astra_d5_s12-14-19-20_result.json').read_text())
 W=next(z for z in J['winners']if z['shape']==list(goal))
 C=json.loads(Path('audit_D47_'+'x'.join(map(str,goal))+'_gauge_transvections_result.json').read_text())
 Z=json.loads(Path('26x52x94_m58721_Q_D43-multilevel-dyadic-gauge-certificate.json').read_text())
 P=W['partitions'];F0=Z['outer']['file'];pi=tuple(W['permutation'])
 @memo(None)
 def data(K):
   _,L=leaf(K);c0=[[0]*(K[j]*K[(j+1)%3])for j in range(3)]
   for w,U in L:
      for j,R in enumerate(U):
         for x,d in R:c0[j][x]+=1
   return c0,L
 C0=[]
 for name,H in [('baseline',W['axis_gauges']),('dyadic_transvection',C['gauges'])]:
   K,T=outer_mats(F0,pi,H);P0=[0]*3;n=0;bad=0;closed=burs=0
   for w,U in T:
      V=[tuple((i//K[(j+1)%3],i%K[(j+1)%3],z)for i,z in X)for j,X in enumerate(U)]
      q=tuple(min(max(P[j][a]for a,b,c in V[j]),max(P[j][b]for a,b,c in V[(j-1)%3]))for j in range(3))
      M=[];X0,L=data(q);n+=len(L)
      for j in range(3):
         k=(j+1)%3
         M.append([sum(i<P[j][a] and h<P[k][b]for a,b,c in V[j])for i,h in product(range(q[j]),range(q[k]))])
         P0[j]+=sum(x*y for x,y in zip(M[j],X0[j],strict=True))
      for w,V0 in L:
        bad+=int(not all(any(M[j][u]for u,c in X)for j,X in enumerate(V0)))
   assert n==Z['rank'] and not bad
   B=[P0[0]-n,P0[1]-n,P0[2]-goal[0]*goal[2]]
   C0.append(dict(name=name,products=n,all_active=True,mode_support_counts=P0,mode_naive_additions=B,total_naive_additions=sum(B)))
   print(C0[-1],flush=True)
 O=dict(shape=goal,cases=C0,savings=C0[0]['total_naive_additions']-C0[1]['total_naive_additions'],scope='Summed supports of each physical factor via exact weighted block occupancies. One signed sum per factor; no common subexpression sharing, no scalar-operation allowance counted.')
 Path('audit_D47_'+'x'.join(map(str,goal))+'_compound_naive_cost_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))))
