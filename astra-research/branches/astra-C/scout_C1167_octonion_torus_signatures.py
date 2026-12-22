#!/usr/bin/env python3
"""Enumerate finite cyclic signatures in split triality torus, exact small coefficients."""
from itertools import product
import numpy as np
from pathlib import Path
import json
from verify_C1157_octonion_rational_23_self_contained import target,P,SIG
from verify_C1160_octonion_local_compression import rat_rref

def basis(q):
    z=np.zeros((8,8),complex);vs=[]
    for i in range(8):
        j=i^q
        if i>j:continue
        vs.extend((i,j));z[len(vs)-2,i]=1;z[len(vs)-2,j]=1j;z[len(vs)-1,i]=1;z[len(vs)-1,j]=-1j
    return z

def split():
    T=np.array([target(i,j,k) for i,j,k in product(range(8),repeat=3)]).reshape(8,8,8)
    W=np.zeros((8,8),int)
    for i,p in enumerate(P):W[p,i]=SIG[i]
    T=np.einsum('pi,qj,rk,ijk->pqr',W,W,W,T,optimize=False)
    for abc in product(range(1,8),repeat=3):
        A,B,C=(basis(q) for q in abc)
        X=np.einsum('pi,qj,rk,ijk->pqr',A,B,C,T,optimize=True)
        nz=[tuple(map(int,z)) for z in np.argwhere(X!=0)]
        if len(nz)<=32:
            mat=[[sum((1 if q[i]%2==0 else -1) for i in range(3) if j==4*i+q[i]//2) for j in range(12)] for q in nz]
            rr,ps=rat_rref(mat)
            if len(ps)==8:return X,abc,nz,mat
    raise Exception

def signatures(p,mat):
    rr,ps=rat_rref(mat);free=[j for j in range(12) if j not in ps]
    out={}; ts={}
    for d in product(range(p),repeat=len(free)):
        w=[0]*12
        for j,k in zip(free,d):w[j]=k
        for i,j in enumerate(ps):w[j]=(-sum(int(rr[i][k].numerator)*pow(int(rr[i][k].denominator),-1,p)*w[k] for k in free))%p
        assert all(not sum(a*b for a,b in zip(w,r))%p for r in mat)
        if not any(w):continue
        arr=[[s for v in w[4*i:4*i+4] for s in (v,-v%p)] for i in range(3)]
        fixed=tuple(a.count(0) for a in arr)
        du=tuple(tuple(a.count(i) for i in range(p)) for a in arr)
        dim=sum(du[0][i]*du[1][j]*du[2][(-i-j)%p] for i,j in product(range(p),repeat=2))
        k=(dim,tuple(sorted(fixed)))
        out[k]=out.get(k,0)+1
        ts.setdefault(k,arr)
    return out,ts

if __name__=='__main__':
 X,abc,nz,mat=split();print('paired axes',abc,'literal support',len(nz)); print({complex(X[q]) for q in nz})
 out={}
 for p in (3,5,7,11):
    d,ex=signatures(p,mat); rows=sorted(d)
    print(p,[(s,d[s]) for s in rows[:20]])
    out[p]=[dict(invariant_dimension=s[0],fixed_dims=s[1],count=d[s],example=ex[s]) for s in rows]
 rows=[(q,int(X[q].real),int(X[q].imag)) for q in nz]
 Path('C-FMM-1167-SPLIT-TRIALITY-TORUS-SIGNATURES.json').write_text(json.dumps(dict(basis_axes=abc,terms=rows,order_signatures=out),indent=2)+'\n')
