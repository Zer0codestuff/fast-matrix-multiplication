"""Reproduce the published 9x15x20 serendipitous seed as exact grid substitutions."""
from collections import defaultdict,Counter
from itertools import combinations,product
from pathlib import Path
from fractions import Fraction as F
import sys,json,time
from scipy.optimize import Bounds,LinearConstraint,milp
from scipy.sparse import lil_matrix
import numpy as np
from compose_E20_exact_rectangular import pack
p=Path(__file__).resolve().parent
def sources():
 q=p.parents[2]/'.local/ref/FastMatrixMultiplication/schemes/results/serendipitous_base'
 f=next(q.glob('3x5x10_m115_e3a3f605*.json'));J=json.load(open(f));n=tuple(J['n'])
 X=pack(n,[(F(1),tuple({i:F(v)for i,v in enumerate(row)if v}for row in T))for T in zip(J['u'],J['v'],J['w'],strict=True)])
 return X,str(f)
def solve(maxsize=7):
 t0=time.perf_counter();(n,T),_=sources();N=96
 R={h:int(r)for r,h in zip((p/'E48-rank-table-expanded_astra-adaptive-cap96.txt').read_text().split(),((a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)),strict=True)}
 I=(3,3,2);out=[]
 for h in range(3):
    ax=[h,(h+1)%3,(h+2)%3];U=defaultdict(dict)
    for k,(w,t)in enumerate(T):
        a,b=tuple(t[h]),tuple(t[ax[2]]);assert b not in U[a]
        U[a][b]=k
    def add(rows,columns,kind):
        dims=[1,len(rows),len(columns)];q=list(I)
        for i,j in enumerate(ax):q[j]*=dims[i]
        L=[U[a][b]for a,b in product(rows,columns)];s=R[tuple(sorted(q))];delta=15*len(L)-s
        if delta>0:out.append(dict(axis=h,rows=len(rows),columns=len(columns),r=s,shape=q,indices=L,score=delta))
    for k,A in U.items():
        for j in range(2,min(len(A),maxsize)+1):
          for L in combinations(A,j):add([k],L,'row')
    # Enumerate row groups whose column intersection contains at least one edge.
    V=defaultdict(list)
    for a,B in U.items():
        for b in B:V[b].append(a)
    for k,A in V.items():
        for j in range(2,min(len(A),maxsize)+1):
          for L in combinations(A,j):
             C=set(U[L[0]])
             for x in L[1:]:C.intersection_update(U[x])
             if k!=min(C):continue  # each row choice once
             for jj in range(1,min(len(C),maxsize)+1):
                 for W in combinations(sorted(C),jj):add(L,W,'grid')
 out=sorted(out,key=lambda a:(-a['score'],a['axis'],a['indices']))
 M=lil_matrix((len(T),len(out)),dtype=np.int8)
 for j,u in enumerate(out):M[u['indices'],j]=1
 s=np.array([v['score']for v in out]);v=milp(-s,integrality=np.ones(len(out)),bounds=Bounds(0,1),constraints=LinearConstraint(M.tocsc(),0,1),options=dict(time_limit=8))
 assert v.x is not None
 X=[t for x,t in zip(v.x,out,strict=True)if x>.5];C=15*len(T)-sum(t['score']for t in X)
 assert len({k for t in X for k in t['indices']})==sum(len(t['indices'])for t in X)
 W=dict(outer=n,inner=I,subsets=len(out),items=len(X),rank=C,gain=15*len(T)-C,groups=X,other=sorted(set(range(len(T)))-{k for t in X for k in t['indices']}),grid_shapes=dict(Counter('x'.join(map(str,t['shape']))for t in X)),seconds=time.perf_counter()-t0)
 (p/'E52-9x15x20-published-bud-grid-cover.json').write_text(json.dumps(W,indent=2)+'\n')
 print({k:v if k!='groups'else v[:4]for k,v in W.items()},flush=True)
if __name__=='__main__':solve()
