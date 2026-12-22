#!/usr/bin/env python3
"""One-cell triangular-tensor cyclic monomial search; exact verification of any rational weights."""
from itertools import product
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
import numpy as np
WANT={(0,0):0,(1,1):0,(3,2):0,(2,0):1,(3,1):1,(2,2):2}
ps=list(product(range(4),range(3)))
E={(i,j):np.array([int(k==i) for k in range(4)]+[int(k==j) for k in range(3)]) for i,j in ps}
def main(R):
    checked=0;lp=0
    for A0,B0,C0,P0,Q0 in product(range(R),repeat=5):
        A=(0,A0,B0,C0);B=(0,P0,Q0)
        positions={p:(A[p[0]]+B[p[1]])%R for p in ps}
        wanted={}
        for p,c in WANT.items():
            pos=positions[p]
            if pos in wanted and wanted[pos][0]!=c: break
            wanted.setdefault(pos,(c,p))
        else:
            checked+=1
            L=[];H=[]
            for p in ps:
                pos=positions[p]
                if pos not in wanted:continue
                q=wanted[pos][1];lhs=E[p]-E[q]
                if p in WANT and np.any(lhs):H.append(lhs)
                if p not in WANT:L.append(lhs)
            if L and (not all(np.any(x) for x in L) or any(np.array_equal(x,-y) for x in L for y in L)):continue
            lp+=1
            ans=linprog(np.zeros(7),A_ub=-np.array(L) if L else None,b_ub=-np.ones(len(L)) if L else None,A_eq=np.array(H) if H else None,b_eq=np.zeros(len(H)) if H else None,bounds=[(None,None)]*7,method='highs')
            if not ans.success:continue
            vals=[Fraction(float(x)).limit_denominator(10**4) for x in ans.x]
            scale=lcm(*(x.denominator for x in vals))
            zz=np.array([int(x*scale) for x in vals]);assert all(x@zz>0 for x in L) and all(x@zz==0 for x in H)
            print('WITNESS',R,A,B,zz.tolist(),wanted,checked,lp);return
    print('negative',R,checked,lp)
if __name__=='__main__':
    main(5)
