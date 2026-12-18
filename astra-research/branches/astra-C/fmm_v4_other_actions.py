"""Canonical faithful internal projective V4 actions on three 3D vertices.
Initial exact flatten/Koszul and orbit-cover bounds for rank of MM_3."""
from itertools import product, permutations, combinations
from functools import lru_cache
from math import comb
from pathlib import Path
import numpy as np
import z3
import json

TYPES=((0,0,0),(0,0,1),(0,0,2),(0,0,3),(1,2,3))
G=(0,1,2,3)
PATTERNS=list((p,q,p^q) for p,q in product(G,repeat=2))
def parity(x):return x.bit_count()%2
def canonical(Q):
    reps=[]
    for p in permutations((1,2,3)):
        d=dict(zip(G,(0,)+p))
        q=tuple(tuple(sorted(d[a] for a in v)) for v in Q)
        reps.append(tuple(sorted(q)))
    return min(reps)
def profiles():
    out=set()
    for Q in product(TYPES,repeat=3):
        gen={a^b for Y in Q for a,b in product(Y,repeat=2)}
        if len(gen)>2:out.add(canonical(Q))
    return sorted(out)

F=101
def modrank(M):
    M=np.array(M,dtype=np.int64)%F
    h,w=M.shape
    p=0
    for j in range(w):
        ids=np.flatnonzero(M[p:,j])
        if not len(ids):continue
        q=p+ids[0]
        M[[q,p]]=M[[p,q]]
        M[p] = (M[p]*pow(int(M[p,j]),-1,F))%F
        M[p+1:] = (M[p+1:]-M[p+1:,j:j+1]*M[p])%F
        p+=1
        if p==h:break
    return p

def koszul(T,p):
    A,B,C=T.shape
    src=list(combinations(range(A),p))
    dest={s:j for j,s in enumerate(combinations(range(A),p+1))}
    F0=np.zeros((len(dest)*C,len(src)*B),dtype=np.int64)
    for k,i,j in zip(*np.nonzero(T)):
      for l,S in enumerate(src):
        if k in S:continue
        R=tuple(sorted((k,)+S))
        r=dest[R]
        F0[r*C+j,l*B+i]+=(-1)**R.index(k)*T[k,i,j]
    return (modrank(F0)+comb(A-1,p)-1)//comb(A-1,p)

@lru_cache(None)
def tbounds(shape,points):
    T=np.zeros(shape,dtype=np.int64)
    for t in points:T[t]=1
    B=max(shape)
    for a in range(3):
        U=np.moveaxis(T,a,0)
        if U.shape[0]<=7:
            for p in (1,2):
                if p<U.shape[0]:B=max(B,koszul(U,p))
    return B

def data(Q):
    grades=[[(Q[f][i]^Q[(f+1)%3][j]) for i,j in product(range(3),repeat=2)] for f in range(3)]
    result=[]
    dims=[tuple(row.count(p) for p in G) for row in grades]
    for ps in PATTERNS:
        support=[]
        for i,j,k in product(range(3),repeat=3):
            t=(3*i+k,3*k+j,3*j+i)
            if all(grades[f][t[f]]==ps[f] for f in range(3)):support.append(t)
        if not support:
            result.append(dict(pattern=ps,required=0,mode=(0,0,0),mm2=False,terms=0))
            continue
        variables=[sorted({x[f] for x in support}) for f in range(3)]
        mode=tuple(map(len,variables))
        # All three flattenings have disjoint row supports, so the active
        # coefficient counts are exactly their ranks.
        points=tuple(tuple(variables[f].index(x[f]) for f in range(3)) for x in support)
        blocks=[]
        for u in G:
            t=tuple((u,u^ps[0],u^ps[0]^ps[1])[f] for f in range(3))
            ab=tuple(Q[f].count(t[f]) for f in range(3))
            if all(ab):blocks.append(ab)
        nscalar=blocks.count((1,1,1))
        if len(blocks)==1 and 2 in blocks[0]:
            T0=list(blocks[0]);T0.remove(2);p0,q0=T0
            b=(3*p0*q0+max(p0,q0)+1)//2 # Hopcroft–Kerr, projective-dual shapes included
        elif (2,2,2) in blocks:
            b=7+nscalar
        else:b=max(mode)
        if len(support)>max(mode) and max(mode)<=7:
            b=max(b,tbounds(mode,points))
        result.append(dict(pattern=ps,required=b,mode=mode,mm2=blocks==[(2,2,2)],terms=len(support),blocks=blocks))
    return dims,result

def cover(u,dims,rows,budget=22):
    out=[]
    for v in range((budget-4*u)//2+1):
        w=budget-4*u-2*v
        S=z3.Solver()
        A=[z3.Int(f'a{i}') for i in range(12)]
        B=[z3.Int(f'b{i}') for i in range(16)]
        S.add(*(x>=0 for x in A+B),z3.Sum(A)==v,z3.Sum(B)==w)
        cosets=[(e,p,q) for e in (1,2,3) for p,q in product(range(2),repeat=2)]
        for idx,R in enumerate(rows):
            p,q,r=R['pattern']; b=R['required']
            if b==0:continue
            groups=[x for x,(e,i,j) in zip(A,cosets) if parity(e&p)==i and parity(e&q)==j]
            S.add(u+z3.Sum(groups)+B[idx]>=b)
        rr=S.check()
        if rr==z3.sat:out.append((u,v,w))
    return out
if __name__=="__main__":
    O=[]
    for Q in profiles():
        dims,rows=data(Q)
        profile=[x for u in range(6) for x in cover(u,dims,rows)]
        d=dict(action=Q,dims=dims,grade_data=rows,cover22=profile)
        O.append(d);print(Q,[(x['pattern'],x['required']) for x in rows if x['required']],len(profile),flush=True)
    Path('C-FMM-63-other-V4-action-profiles.json').write_text(json.dumps(O,indent=2))
