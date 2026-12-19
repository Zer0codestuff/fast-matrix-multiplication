"""Find 3-term tangent triples in known rank-23 MM3 schemes, exactly over F2."""
import argparse,glob,json,hashlib
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import numpy as np
from fmm_laderman_internal import autos

def file_read(f):
    J=json.loads(Path(f).read_text());m=J['m'];assert J['n']==[3,3,3] and m==23
    if 'u_fresh' not in J:
        arr=[np.asarray(J[x],dtype=object) for x in 'uvw']
        if not all(x.shape==(m,9) for x in arr):return None
        return arr
    def dense(x,n):
        D=list(np.eye(n,dtype=object))
        def co(row):
            return sum((Fraction(c['value'])*D[c['index']] for c in row),start=np.zeros(n,dtype=object))
        for row in J.get(f'{x}_fresh',[]):D.append(co(row))
        return np.array([co(r) for r in J[x]],dtype=object)
    return dense('u',9),dense('v',9),dense('w',23).T

def binary(x):
    p=Fraction(x)
    return int(p.numerator*pow(p.denominator,-1,2)%2)

def compact(A):
    U=[np.vectorize(binary)(X).astype(int) for X in A]
    T=np.einsum('ia,ib,ic->abc',*U)%2
    assert all(T[a,b,c]==(a%3==b//3 and b%3==c//3 and c%3==a//3) for a,b,c in np.ndindex(*T.shape))
    P=np.asarray(U)
    K=(P*(1<<np.arange(9))[None,None,:]).sum(axis=2)
    assert np.min(K)>0
    return [tuple(map(int,x)) for x in K]

def tangent(R):
    S={}
    for i,T in enumerate(R):
        for f in range(3):S.setdefault((f,T[(f+1)%3],T[(f+2)%3]),[]).append(i)
    o=set()
    for i,j in combinations(range(len(R)),2):
        X,Y=R[i],R[j]
        eq=[f for f in range(3) if X[f]==Y[f]]
        if len(eq)!=1:continue
        f=eq[0];g,h=(f+1)%3,(f+2)%3
        for A,B in ((X,Y),(Y,X)):
            c=(f,A[g],B[h])
            for k in S.get(c,[]):
                if R[k][f]==X[f]:continue
                o.add(tuple(sorted((i,j,k))))
    return sorted(o)

def data():
    U,_=autos()
    o=[('Laderman exact',np.asarray(U))]
    pref='../../../.local/ref/FastMatrixMultiplication/schemes'
    for f in sorted(glob.glob(pref+'/**/*3x3x3*m23*.json',recursive=True)):
        J=file_read(f)
        if J is None:continue
        o.append((f,J))
    return o

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    o=[]
    for f,J in data():
        if isinstance(J,np.ndarray):U=[J[:,i].reshape(23,9) for i in range(3)]
        else:U=J
        try:R=compact(U)
        except (ValueError,TypeError) as e:
            print(Path(f).name,'not 2-integral',flush=True);continue
        tan=tangent(R)
        o.append(dict(src=Path(f).name,terms=R,matched=tan,verified_mod2_coefficients=729))
        print(Path(f).name,len(tan),flush=True)
    Path(a.out).write_text(json.dumps(o,indent=2))
