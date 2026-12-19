"""Generate new exact HK outer spans by first creating a middle coalescence."""
import argparse,glob,json
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_involution_hk_circuit import dense_source

def prop(A,B):
    k=next((i for i,x in enumerate(A) if x),None)
    if k is None:return None
    t=B[k]/A[k]
    if t and all(b==t*a for a,b in zip(A,B)):return t

def coord(U,V,W):
    M=Matrix.hstack(Matrix(U.tolist()),Matrix(V.tolist()))
    if M.rank()!=2:return None
    try:t,r=M.gauss_jordan_solve(Matrix(W.tolist()))
    except ValueError:return None
    assert len(r)==0
    return tuple(map(Q,t))

def stack(X,Z):
    return Matrix(np.einsum('ia,ic->iac',X,Z).reshape(11,36).tolist())

def pack(T):
    U=[v.copy() for v in T]
    for j in (0,2):
        for i in range(11):
            n=lcm(*(x.denominator for x in U[j][i]))
            U[j][i]*=n;U[1][i]/=n
    return [U[j].astype(int).tolist() if j!=1 else [[str(x) for x in y] for y in U[j]] for j in range(3)]

def total(T):
    H=np.zeros((6,4,6),dtype=object)
    for a,y,c in zip(*T):H+=a[:,None,None]*y[None,:,None]*c[None,None,:]
    return H

def run(inputs,opt):
    seen=set()
    for d in inputs:
        A,C=(np.array(d[k],dtype=object) for k in ('A','C'))
        seen.add(tuple(stack(A,C).rref()[0]))
    result=[]
    sources=sorted(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True))
    for f in sources:
        X,Y,Z,H=dense_source(f)
        G=[np.vectorize(Q)(V.astype(object)) for V in (X,Y,Z)]
        seen.add(tuple(stack(G[0],G[2]).rref()[0]))
        assert np.array_equal(total(G),H)
        for side in (0,2):
            other=2-side
            for i,j in combinations(range(11),2):
                s=prop(G[side][i],G[side][j])
                if not s:continue
                for a,b in ((i,j),(j,i)):
                    q=prop(G[side][a],G[side][b]);assert q
                    for k in range(11):
                        if k in (a,b):continue
                        c=coord(G[1][a],G[1][b],G[1][k])
                        if not c or not all(c):continue
                        t=c[0]/c[1]
                        R=[p.copy() for p in G]
                        R[other][b]*=q;R[side][b]=R[side][a]
                        R[1][b]+=t*R[1][a];R[other][a]-=t*R[other][b]
                        assert np.array_equal(total(R),H)
                        w=prop(R[1][b],R[1][k]);assert w
                        R[2][k]*=w;R[1][k]=R[1][b]
                        for x,y in ((b,k),(k,b)):
                            for alpha in (1,-1,2)[:opt]:
                                U=[p.copy() for p in R]
                                U[0][y]+=alpha*U[0][x];U[2][x]-=alpha*U[2][y]
                                assert np.array_equal(total(U),H)
                                key=tuple(stack(U[0],U[2]).rref()[0])
                                if key in seen:continue
                                seen.add(key)
                                A0,Y0,C0=pack(U)
                                trace=dict(src=Path(f).name,initial_common_side=side,stage1=[a,b,str(t),k],
                                           stage2=[x,y,alpha],checked_coefficients=144,A=A0,Y=Y0,C=C0)
                                result.append(trace)
    return result

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--steps',type=int,default=3);a=P.parse_args()
    base=json.loads(Path('C-FMM-73-HK-sheared-exact-seeds.json').read_text())
    out=run(base,a.steps)
    Path(a.out).write_text(json.dumps(out,indent=2));print('new exact spans:',len(out))
