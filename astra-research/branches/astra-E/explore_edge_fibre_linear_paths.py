"""Follow exact non-flip linear tangent paths and scan singular collisions/rank drops."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import isqrt
from pathlib import Path
from random import Random
from time import perf_counter
import json
from edge_pair_fibre_neighbor_scout import analyze,flip_cases,raw,abstract
from edge_pair_collision_beam import canonical,delta,exchanges,merge
from obstruction_collision_packet_ranks import P,basis
from rankone_slice_locus_packets import kernel
HERE=Path(__file__).resolve().parent

def roots(q0):
    a,b,c=map(F,q0)
    if c==0:return [-a/b] if b else []
    d=b*b-4*a*c
    if d<0:return []
    x,y=isqrt(d.numerator),isqrt(d.denominator)
    if x*x!=d.numerator or y*y!=d.denominator:return []
    t=F(x,y);return [(-b+t)/(2*c),(-b-t)/(2*c)]

def critical(D):
    out=set()
    for i,k in combinations(range(len(D)),2):
        for j in range(3):
            (A,B),(C,E)=D[i][j],D[k][j]
            if not any(B) and not any(E):continue
            R=[];H=[t for t in range(len(A)) if A[t] or B[t] or C[t] or E[t]]
            for a,b in combinations(H,2):
                U=A[a]*C[b]-C[a]*A[b];V=A[a]*E[b]+B[a]*C[b]-C[a]*B[b]-E[a]*A[b];W=B[a]*E[b]-E[a]*B[b]
                if U or V or W:R.append((U,V,W))
            if R:
                out.update(t for t in roots(R[0]) if t and all(x+y*t+z*t*t==0 for x,y,z in R))
    return out

def pair_kernel_reduction(T):
    n=len(T)
    for j in range(1,4):
        k,l=(j%3)+1,((j+1)%3)+1;M=defaultdict(dict)
        for i,t in enumerate(T):
            for a,u in enumerate(t[k]):
                if not u:continue
                for b,v in enumerate(t[l]):
                    if v:M[a,b][i]=u*v
        A=[[q.get(i,0) for i in range(n)] for q in M.values()]
        if len(basis(A))==n:continue
        rr=kernel(A,n)
        if not rr:continue
        v=rr[0];i=next(i for i,t in enumerate(v) if t);G=[]
        for k,t in enumerate(T):
            if k==i:continue
            a=list(t);a[j]=tuple(x-y*v[k]/v[i]*T[i][0]/t[0] for x,y in zip(t[j],T[i][j]));G.append(a)
        U=canonical(G);assert not delta(T,U)
        return U

def try_run(nmax,seed):
    root=canonical((w,*v) for w,v in abstract());switch=list(flip_cases(root));rng=Random(seed);rng.shuffle(switch)
    checked=0;states=set();data=[];before=perf_counter();dest=HERE/f'edge-pair-fibre-paths-{seed}.json'
    for k,(fid,T) in enumerate(switch[:nmax]):
        d,W=analyze(T);num=Counter()
        if W:V=W
        else:
            V=None
            for y in d['linear_paths']:
                V0=list(map(F,y))
                D=[[(T[i][j+1],V0[(3*i+j)*13:(3*i+j+1)*13]) for j in range(3)] for i in range(len(T))]
                C=critical(D);P0=C|{F(j,k) for k in (1,2) for j in (-2,-1,1,2)}
                num['critical']+=len(C)
                for a in sorted(P0):
                    U=canonical((t[0],*(tuple(x+a*y for x,y in zip(A,B)) for A,B in D[i])) for i,t in enumerate(T))
                    if U in states:continue
                    states.add(U);checked+=1;assert not delta(root,U)
                    if len(U)<24:V=U;break
                    V=merge(U) or pair_kernel_reduction(U)
                    if V:break
                    for W in exchanges(U):
                        if W in states:continue
                        states.add(W);checked+=1
                        V=merge(W) or pair_kernel_reduction(W)
                        if V:break
                    if V:break
                if V:break
        row=dict(flip=fid,linear_paths=len(d['linear_paths']),counts=num,seen=len(states));data.append(row)
        print(k,row,'sec',round(perf_counter()-before,1),flush=True)
        if V:
            assert len(V)<24 and not delta(root,V)
            dest.write_text(json.dumps(dict(gain=True,rank=len(V),witness=[[str(w),*X] for w,*X in V],data=data),indent=2));return
    dest.write_text(json.dumps(dict(gain=False,checked=checked,data=data),indent=2))
if __name__=='__main__':try_run(int(__import__('sys').argv[1]),int(__import__('sys').argv[2]))
