"""Exact dual sparse contractions of the HK rank11 + one-circuit templates."""
from itertools import product,combinations
from pathlib import Path
from functools import lru_cache
import argparse,glob,json
import numpy as np
from sympy import Matrix
from fmm_involution_hk_circuit import dense_source,all_circuits

@lru_cache(maxsize=50000)
def null(rows):return Matrix(rows).nullspace()

def get(A):
    return tuple(tuple(map(int,a)) for a in A)

def witness(A,live):
    A=get(A); n=len(A)
    out={}
    for m in (1,2):
        for S in combinations(range(n),m):
            if not all(s in live for s in S):continue
            R=tuple(A[j] for j in range(n) if j not in S)
            N=null(R)
            for x in N+[a+b for a,b in combinations(N,2)]:
                if x.reshape(3,2).rank()<m:continue
                T=tuple(k for k,a in enumerate(A) if any(v!=0 for v in x.T*Matrix(a)))
                if len(T)<m: return dict(error='too few retained terms',support=T,witness=list(map(str,x)),rank=m)
                assert T==S
                out[S]=list(map(str,x));break
    return dict(contractions=out)

def rspan(A,S):
    return Matrix([list(map(int,A[i])) for i in S]).rank() if S else 0

def test_case(A,C,fix):
    # Transpose C to the same (3,2) format.
    pairs=[i for i in range(len(A)) if i not in fix]
    M=A[pairs];N=C[pairs].reshape(10,2,3).transpose(0,2,1).reshape(10,6)
    S=list(range(10))
    if min(rspan(M,S),rspan(N,S))!=6:return dict(error='pair even span <6')
    L=witness(M,S);R=witness(N,S)
    if 'error' in L or 'error' in R:
        return L if 'error' in L else R
    F0={u for s in L['contractions'] for u in s};F1={u for s in R['contractions'] for u in s}
    out=dict(L=[(tuple(pairs[i] for i in s),v) for s,v in L['contractions'].items()],
             R=[(tuple(pairs[i] for i in s),v) for s,v in R['contractions'].items()])
    T=sorted(F0&F1)
    if T:out.update(error='paired opposite mixed factors both forced nonzero and zero',witness=[pairs[i] for i in T])
    else:
        lr=rspan(M,[i for i in S if i not in F1]),rspan(N,[i for i in S if i not in F0])
        if min(lr)!=6:out.update(error='rank of unforced columns <6 after dual pins',ranks=lr)
    return out

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    names=sorted(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True))
    out=[]
    for f in names:
        A,Y,C,_=dense_source(f)
        for side,support,U,V,W,t in all_circuits(A,Y,C):
            for fix in combinations([i for i in range(12) if i not in support],2):
                out.append(dict(src=Path(f).name,side=side,support=support,fix=fix,result=test_case(U,W,fix)))
    S={}
    for x in out:
        k=x['result'].get('error','retained');S[k]=S.get(k,0)+1
    Path(a.out).write_text(json.dumps(dict(counts=S,results=out),indent=2));print(S)
