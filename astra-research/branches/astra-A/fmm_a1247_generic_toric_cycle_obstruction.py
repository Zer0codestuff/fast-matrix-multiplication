"""Global Newton cone of coordinatewise cyclic product obstructions; exact certificates."""
from pathlib import Path
import itertools as it,json,collections as co
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
import fmm_a1237_portal_native_shears as m
def exponent_data():
    D={}
    for i,F in enumerate(m.TAPE):
        for a,b,c in it.product(range(6),repeat=3):
            t=(a*6+b,b*6+c,c*6+a)
            A,B,C=[U.get(k,())for U,k in zip(F,t)]
            for (p,u),(q,v),(r,w)in it.product(A,B,C):
                e=tuple(i+j+k for i,j,k in zip(p,q,r))
                D.setdefault(e,(i,t,p,q,r))
    return D
def exactpositive(A,v):
    # Return nonnegative rational cone certificate for target v, not a floating-point decision.
    B=np.array(A,dtype='float64').T
    P=linprog(np.zeros(len(A)),A_eq=B,b_eq=np.array(v),bounds=(0,None),method='highs')
    if not P.success:return None
    b=[(i,Q(float(x)).limit_denominator(10000))for i,x in enumerate(P.x)if x>1e-10]
    assert all(t>0 for i,t in b)
    assert [sum(t*A[i][j]for i,t in b)for j in range(len(v))]==list(v)
    return [[i,str(t)]for i,t in b]
def main():
    D=exponent_data(); U=list(D)
    records={}
    for sgn in (1,-1):
        A=[tuple(x-(sgn==-1 and i==6)*6 for i,x in enumerate(y))for y in U]
        A.append(tuple(sgn*(j==6)for j in range(12)))
        F={}
        unseen=[]
        for j in range(12):
            for d in (-1,1):
                e=tuple(d*(k==j)for k in range(12))
                v=exactpositive(A,e)
                if v is not None:F[str((j,d))]=v
                else:unseen.append((j,d))
        print('sign',sgn, 'cone rows',len(A), 'coordinate non-neg proofs',len(F),'unproven',unseen,flush=True)
        records[str(sgn)]=dict(proofs=F,unproven=unseen)
    with Path('FMM-A1247-generic-toric-global-cone-result.json').open('x')as file:
        json.dump(dict(exponents=[[v,W]for v,W in D.items()],cones=records),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
