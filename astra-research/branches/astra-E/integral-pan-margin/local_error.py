#!/usr/bin/env python3
"""Rank witnesses and fixed-pair absorption tests for the one-sided error."""
import sys,json,math,random
from itertools import product,combinations,permutations
from collections import Counter
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from triple_koszul import reduce
from margin import Tape
P=101
class Formal(Tape):
    def __init__(self,flags,same):
        self.flags=flags;self.w=[1,1 if same else -1]
        self.tight=False
    def x(self,a,f,g,i,j):return {(2*i+j)*4+2*f+g:1}
    def y(self,a,f,g,i):
        return {16+4*i+2*f+g:1} if self.flags[(a+1)%3][g] else {}
def flat(rows,a):
    b,c=(a+1)%3,(a+2)%3
    return [{u*24+v:x*y for u,x in t[b].items()for v,y in t[c].items()}for s,t in rows if t[b] and t[c]]
def actual(rows,a):
    b,c=(a+1)%3,(a+2)%3
    Z={}
    for s,T in rows:
        for i,j,k in product(*T):
            ids=[i,j,k]
            D=Z.setdefault(ids[a],{})
            l=24*ids[b]+ids[c]
            D[l]=D.get(l,0)+s*math.prod(t[u]for t,u in zip(T,ids))
    return list(Z.values())
def kos(rows,ds,order,q,pp,seed):
    g=random.Random(seed)
    Mm=[[g.randint(-2,2)for _ in range(ds[order[0]])]for _ in range(q)]
    Y=list(combinations(range(q),pp))
    Z={k:i for i,k in enumerate(combinations(range(q),pp+1))}
    d=ds[order[1]];e=ds[order[2]];V=[{} for _ in range(len(Y)*d)]
    for s,A in rows:
        U,B,C=[A[i]for i in order]
        u=[sum(Mm[i][k]*v for k,v in U.items())for i in range(q)]
        for j,L0 in enumerate(Y):
            D=[(Z[tuple(sorted((*L0,j0)))]*e,s*u[j0]*(-1)**sum(j1<j0 for j1 in L0))for j0 in range(q)if j0 not in L0 and u[j0]]
            for b,v in B.items():
                R=V[j*d+b]
                for c,w in C.items():
                    for k,x in D:R[k+c]=R.get(k+c,0)+x*w*v
    r=len(reduce(V,len(Z)*e,P))
    return r,math.comb(q-1,pp)
def work(f,same):
    T=Formal([[int(f[2*i+b])for b in range(2)]for i in range(3)],same)
    r0=[v for v in T.margin(0,0,1) if all(v[1])]
    R=[v for i,j in [(0,1),(1,0)] for v in T.margin(0,i,j) if all(v[1])]
    ac=[len(reduce(actual(r0,a),576,P))for a in range(3)]
    d=list(map(len,[sorted(set().union(*(t[a]for _,t in r0)))for a in range(3)]))
    J=[{v:i for i,v in enumerate(sorted(set().union(*(t[a]for _,t in r0))))}for a in range(3)]
    rows=[(s,[{J[a][i]:v for i,v in t[a].items()}for a in range(3)])for s,t in r0]
    K=[]
    for O in permutations(range(3)):
        for q,p in [(3,1),(5,2),(7,3)]:
            if q>d[O[0]]:continue
            u,v=max(kos(rows,d,O,q,p,100*i+99)for i in range(3))
            K.append((math.ceil(u/v),O,q,p,u,v))
    N=[]
    for bit in (0,1):
        for i in (0,1):N.extend(T.pure(bit,i))
        N.extend(T.repeated(bit,0,1))
        for ijk in product(range(2),repeat=3):N.extend(T.mixed(bit,*ijk))
    a0=[];others=[]
    for a in range(3):
        F=flat(N,a);F0=flat([v for v in R if min(v[1][a])>=16],a)
        if not F0:continue
        n=len(reduce(F,576,P))
        a0.append((a,n,len(F0),len(reduce(F+F0,576,P)),
                   sum(len(reduce(F+[u],576,P))==n for u in F0)))
    return dict(flags=f,same_weight=same,terms=len(r0),flattenings=ac,koszul=max(K,default=None),fixed_pairs=a0)
if __name__=='__main__':
    for f,b in product(('100000','110000','101010','101001','111111'),(False,True)):
        print(json.dumps(work(f,b)),flush=True)
