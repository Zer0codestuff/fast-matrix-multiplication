"""Prove the E20 anchor-column completion and all its savings over Q(m)."""
from itertools import product, permutations
from functools import lru_cache as memo
from collections import Counter, defaultdict
from pathlib import Path
from fractions import Fraction as F
import json,sys,time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-E'))
from edge_pair_symbolic_universal import setup
from five_cut_symbolic import K,m,zero,one,vs,virtual_sum,row_options,eval_at
from sympy import Poly, QQ, Symbol

# All term labels below use 0..4 fixed anchors, 5=L, -1=X, and 6+ ordinary.
def tag(q,d):
    k,V,b=q
    return (k,tuple(-1 if i==d else 5 if i==d-1 else i if i<5 else i+1 for i in V),b)

def canon(T):
    k,V,b=T
    def piece(a,L):
        if a<0:return 'X'
        if a==5:return 'L'
        if a<5:return f'f{a}'
        return f'v{L.setdefault(a,6+len(L))-6}'
    def rep(Q):
        L={};return tuple(piece(a,L) for a in Q),L,Q
    _,L,Q=min((rep(V[i:]+V[:i]) for i in range(3)),key=lambda t:t[0]) if k=='triangle_cube' else rep(V)
    return (k,tuple(L.get(a,a) for a in Q),b),L

def key_coords(*t):
    L={}
    return tuple((a,v if v<6 else L.setdefault(v,6+len(L))) for a,v in t)

def coords(d):
    order=[(a,i if i<5 else 5 if i==d-1 else i+1) for a,i in product(range(2),range(d))]
    return ([x for x in order if x in row_options(0,5) and x!=(0,0) or x[1]>=6],
            [x for x in order if x in row_options(2,5) and x!=(0,2) or x[1]>=6])

def range_coords(j,K0):
    active=tuple(sorted(K0));p=max(active,default=5)+1
    V=tuple((a,v) for a,v in product(range(2),(*active,p)))
    deleted=[{(0,0)},set(),{(0,2)}]
    out=[]
    for h in (j,(j+1)%3):
        out.append(tuple(x for x in row_options(h,5) if x not in deleted[h])+V)
    for u in out[0]:
        for v in out[1]+(((0,p+1),(1,p+1)) if u[1]==p else ()):yield u,v

def load_map():
    D=json.loads((HERE/'CROP-COMPLETION-E20-d19-COORDINATES.json').read_text());d=D['d'];t=m+4
    formulas={str(eval_at(q,d-6)):q for q in (one,-one,1/t,-1/t,1/(2*t),-1/(2*t),1/(4*t*t),-(t+1)/t)}
    A,C=coords(d);X={}
    for i,rec in enumerate(D['completion_rows']):
        for j,q in rec:
            u,w=divmod(j,len(A));k=key_coords(C[i],C[u],A[w]);z=formulas[q]
            assert k not in X or X[k]==z,(k,X[k],z)
            X[k]=z
    # Invariance is checked including all zeros, not just listed nonzeros.
    for i,r in enumerate(C):
        D0=dict(D['completion_rows'][i])
        for (h,u),(j,v) in product(enumerate(C),enumerate(A)):
            q=X.get(key_coords(r,u,v),zero);assert str(eval_at(q,d-6))==D0.get(h*len(A)+j,'0')
    return X

def pair_key(T,U):
    # With one ordinary vertex, independently canonicalizing cube rotations
    # cannot change its identity across the pair.
    assert len(vs(*T[1],*U[1]))<=1
    return tuple(sorted((canon(T)[0],canon(U)[0])))

def count_orbit(T,m0):
    z=len(vs(*T[1]));assert z<=1
    return m0 if z else 1

def main():
    start=time.monotonic();f=setup();X=load_map()
    D=json.loads((HERE/'E20-COMPLETION-STRUCTURE-d19.json').read_text());d=D['d'];lens=Counter();poles=set()
    @memo(None)
    def raw(j,T,u,v):
        Q,H=canon(T);H=H.copy()
        uu,vv=tuple((a,x if x<6 else H.setdefault(x,6+len(H))) for a,x in (u,v))
        return f(j,Q,uu,vv)
    def cp(j,T,u,v):
        q=raw(j,T,u,v)
        if j==2:
            q+=sum((virtual_sum((*T[1],u[1],v[1]),lambda b:raw(2,T,(a,b),(0,0))*X.get(key_coords((a,b),u,v),zero))
                    for a in (0,1)),zero)
        poles.add(q.denom)
        return q
    def independent_vanish(j,T):
        r=0
        for u,v in range_coords(j,vs(*T[1])):
            y=cp(j,T,u,v);assert not y,(j,T,u,v,y)
            r+=1
        return r
    M=defaultdict(list)
    for r,L in D['vanish']:
        T=tag(r,d);M[canon(T)[0]].append((T,L))
    for ix,(key,L) in enumerate(sorted(M.items())):
        T,J=L[0]
        assert len(L)==count_orbit(T,d-6)
        lens['vanished_orbit_n'+str(len(vs(*T[1])))]+=1
        lens['coefficient_zero_checks']+=independent_vanish(J[0],T)
        if not (ix%25): print('vanish',ix,len(M),round(time.monotonic()-start,1),flush=True)
    assert len(D['groups'])==1 and D['groups'][0]['mode']==1
    P=defaultdict(list)
    for pair,w in D['groups'][0]['pairs']:
        assert not w and len(pair)==2;T,U=[tag(x,d) for x in pair]
        P[pair_key(T,U)].append((T,U))
    groups_orbits=[];members=set()
    for key,L in sorted(P.items()):
        T,U=L[0];b0=len(vs(*T[1],*U[1]))
        assert len(L)==(d-6 if b0 else 1)
        for t in (T,U):
            x=canon(t)[0]
            assert x not in M and x not in members,(x, len(L))
            members.add(x)
        lens['merged_orbit_n'+str(b0)]+=1
        ratios=[]
        for j in (0,2):
            R=None
            for u,v in range_coords(j,vs(*T[1],*U[1])):
                a,b=cp(j,T,u,v),cp(j,U,u,v)
                if R is None:
                    if not a:
                        assert not b,(T,U,j,u,v)
                        continue
                    assert b,(T,U,j,u,v)
                    R=b/a
                assert b==R*a,(T,U,j,u,v,R,a,b)
                lens['proportionality_coefficient_checks']+=1
            assert R
            ratios.append(str(R));poles.add(R.denom)
        groups_orbits.append((key,ratios))
    S=set()
    for f0 in poles:
        if f0.degree()<=0:continue
        P0=Poly(f0.as_expr(),Symbol('m'),domain=QQ)
        S.update(r for r in P0.ground_roots() if r.q==1 and r>=7)
    assert not S,S
    result=dict(domain='integer d>=13, m=d−6',new_shape=['2d−6','2d','2d−1'],
                source='E20',counts=dict(lens),fill=[(k,str(v)) for k,v in sorted(X.items())],
                merges=groups_orbits,exceptions=[],saved=str(
                    lens['vanished_orbit_n0']+lens['merged_orbit_n0']+m*(lens['vanished_orbit_n1']+lens['merged_orbit_n1'])),
                denominator_polynomials=sorted(str(p) for p in poles),
                runtime_seconds=round(time.monotonic()-start,2))
    (HERE/'E20-BOUNDARY-COMPLETION-QM.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:v for k,v in result.items() if k not in ('fill','merges','denominator_polynomials')},flush=True)

if __name__=='__main__':main()
