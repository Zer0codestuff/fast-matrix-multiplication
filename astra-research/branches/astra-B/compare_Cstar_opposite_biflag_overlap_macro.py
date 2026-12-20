"""Rigorous fractional macro-partition lower prices, with optional exact integer covers."""
from itertools import product
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import math,json,sys,time,numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from regroup_E35_band_matched import leaves
L=leaves()
@lru_cache(None)
def cfg(full):
    U=(4,4,4)
    bad={(0,2),(2,1),(0,1)}|({(0,0),(1,1)}if full else set())
    cell=tuple(w for w in product(*map(range,U))if all((w[h],w[(h+1)%3])not in bad for h in range(3)))
    I={w:i for i,w in enumerate(cell)};R=[];B=[]
    for T in product(range(1,16),repeat=3):
        Q=tuple(tuple(i for i in range(4)if t>>i&1)for t in T);Y=tuple(product(*Q))
        if not all(q in I for q in Y):continue
        X=tuple(I[q]for q in Y);R.append((Q,X));J=np.zeros(len(I),dtype=np.int8);J[list(X)]=1;B.append(J)
    return cell,R,np.array(B,dtype=np.float64).T
def plan(d,m,l,full,integer=False):
    cell,R,B=cfg(full);n=2*d
    W=(m,m,2*l,2*(d-m-l));P=[]
    for Q,X in R:
        a=tuple(sum(W[j]for j in U)for U in Q)
        P.append((L[tuple(sorted(a))],a))
    c=np.array([r for r,z in P],dtype=np.float64);Y=np.ones(len(cell))
    J=linprog(c,A_eq=B,b_eq=Y,bounds=(0,None),method='highs')
    assert J.success
    D=10**6;Z=[math.floor(D*u-1e-4)for u in J.eqlin.marginals]
    v=max(0,max(sum(Z[i]for i in X)-D*int(r)for (Q,X),(r,a)in zip(R,P,strict=True)))
    if v:Z=[z-v for z in Z]
    assert all(sum(Z[i]for i in X)<=D*int(r) for (Q,X),(r,a)in zip(R,P,strict=True))
    lower=(sum(Z)+D-1)//D
    O=dict(lower=lower,dual_num=Z,dual_den=D,num_boxes=len(R),live_cells=len(cell),float_lp=J.fun)
    if integer:
        K=milp(c,integrality=np.ones(len(c)),bounds=Bounds(np.zeros(len(c)),np.ones(len(c))),constraints=LinearConstraint(B,Y,Y),options=dict(time_limit=8.0,mip_rel_gap=0.0))
        if K.x is not None:
            U=[i for i,t in enumerate(K.x)if t>0.5]
            assert np.array_equal(B[:,U].sum(axis=1),Y)
            O.update(macro_rank=sum(P[i][0]for i in U),macro=[(R[i][0],P[i][1],P[i][0])for i in U],integer_completed=K.success)
    return O
def run(cap):
    rr=[];t0=time.monotonic()
    for d in range(8,cap//2+1):
        for m in range(1,d-3):
            for l in range(3,d-m-1):
                n=2*d
                X=min(l*(l-1)+(2*l if m>1 else 0),3*l+(3 if m>1 else 1))
                R=(n**3+9*n*n+17*n+12)//3-16*(math.comb(l+m,3)-math.comb(l,3))-18*m*l-12*m*(m-1)+l*(l-1)+m*X
                Q=plan(d,m,l,True)
                rr.append(dict(d=d,m=m,l=l,format=(n,n,n),rank=R,ordinary=L[n,n,n],**Q))
        if d%5==0:print('done',d,len(rr),time.monotonic()-t0,flush=True)
    for Q in rr:Q['gain']=min(Q['ordinary'],Q['lower'])-Q['rank']
    Z=sorted(rr,key=lambda q:-q['gain']);J=dict(cap=cap,tested=len(Z),wins=sum(q['gain']>0 for q in Z),largest=Z[:22],best_small=[q for q in Z if q['d']<=16][:10],seconds=time.monotonic()-t0,scope='same complete overlap 4-category guard masks; LP macro lower is rigorous via independent exact dual box inequalities, ordinary is full ordinary price prior to clipping; upper formula projected from sparse-guard arc witness')
    Path(f'B-E35-OPPOSITE-BIFLAG-OVERLAP-MACRO-cap{cap}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('largest','best_small')else [{x:y for x,y in a.items()if x!='dual_num'}for a in v[:4]]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 48)
