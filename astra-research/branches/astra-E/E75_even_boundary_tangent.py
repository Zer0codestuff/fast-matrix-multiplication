"""Gauge-fixed exact modular tangent dimensions for n=34 boundary and center."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import numpy as np
from flint import nmod_mat
from edge_pair_collision_beam_open import canonical
import json,time,sys
p=Path(__file__).resolve().parent
P=10000019
def run():
 J=json.load(open(p/'E68-even-boundary-and-center-packets-n34.json'));O=[]
 for A in J:
    if A['kind']=='boundary'and A['i']!=2:continue
    stamp=time.perf_counter();n=A['span'];G=[tuple(tuple(F(c)for c in V)for V in W)for W in A['fac']]
    T=canonical((F(1),*V)for V in G)
    Q=[];cols=[]
    for j,(w,*U)in enumerate(T):
       g={}
       for k in (0,1):g[k]=next(i for i,v in enumerate(U[k])if v)
       for k in (0,1,2):
          a,b=(k+1)%3,(k+2)%3
          for i in range(n):
             if g.get(k)==i:continue
             V=np.zeros(n**3,dtype=np.int64)
             for x,y in product(range(n),repeat=2):
                q=w*U[a][x]*U[b][y]
                if not q:continue
                t=[0]*3;t[k]=i;t[a]=x;t[b]=y
                V[(t[0]*n+t[1])*n+t[2]]=q.numerator*pow(q.denominator,-1,P)%P
             Q.append(V);cols.append([j,k,i])
    X=np.stack(Q,axis=1);R=nmod_mat(X.tolist(),P);r=R.rank()
    A0=dict(kind=A['kind'],d=n,products=len(T),fixed_gauge_cols=len(Q),rank=r,tangent_extra=len(Q)-r,seconds=time.perf_counter()-stamp)
    print(A0,flush=True)
    if n==6:
        N,z=R.nullspace();A0['directions']=[[[*cols[i],int(N[i,j])]for i in range(len(cols))if N[i,j]]for j in range(z)]
    O.append(A0)
 (p/'E75-even-boundary-center-jacobian.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
