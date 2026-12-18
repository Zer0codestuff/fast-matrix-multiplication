"""Exact rational all-dirty D13 atom11 curve; reconstruct, prove, and scout specializations."""
from collections import Counter
from itertools import product,combinations
from fractions import Fraction as Q
from pathlib import Path
import math,json
import sympy as sp
from audit_F_DPS201_reparam_local_diagonal import K,u,x,ff,zero,one,dot,mul
from audit_F_DPS201_full_rational_poles import regularize
from audit_F_DPS201_punctured_strassen import rnorm
from verify_tensor import read,check

def rts(p):
    if not p or not p.degree():return set()
    return {Q(q) for q in sp.Poly(p.as_expr(),x,domain=sp.QQ).ground_roots()}
def fi(q):return K(Q(q))
def reconstruct(q):
    v=list(map(Q,q))
    c0,c1,c2=v[:3]
    if not c2:
        assert not any(v[2:]);return K(c0)+K(c1)*u
    r=v[3]/v[2]
    assert all(v[i]==r*v[i-1] for i in range(3,len(v)))
    return K(c0)+K(c1)*u+K(c2)*u*u/(one-K(r)*u)
def pull():
    W=json.load(open('packet_313_dirty_nonflip_formal_result.json'))
    V=W['full_coeff_series'];d=W['chart_dims'];n=len(V[0])
    S=[]
    for i in range(n):
        S.append([[reconstruct([r[i][k][j] for r in V]) for j in range(d[k])] for k in range(3)])
    nz=0
    for a,b,c in product(*(range(dk) for dk in d)):
        f=sum((A[a]*B[b]*C[c] for A,B,C in S if A[a] and B[b] and C[c]),zero)
        q=sum((Q(A[a])*Q(B[b])*Q(C[c]) for A,B,C in V[0]),Q(0))
        assert f==K(q),(a,b,c)
        nz+=bool(f)
    G=[[[fi(w) for w in v] for v in m] for _,m in W['basis_coordinates']]
    A=[[[dot(g,v) for g in M] for M,v in zip(G,t)] for t in S]
    return W,[[T[0],T[1],[v/3 for v in T[2]]] for T in A],nz
def val3(n):
    k=0
    while n%3==0:
        k+=1;n//=3
    return k
def fstr(V):return [[[str(a.as_expr()) for a in v] for v in t] for t in V]
def score(A):
    r=[]
    for t in A:
        w,V=rnorm(t)
        if not w:continue
        d=w.denominator;p=val3(d);h=d//3**p
        r.append((p,h))
    return (len(r),sum(v!=1 for p,v in r),sum(p>0 or v>1 for p,v in r),sum(p for p,v in r)),r

def sc(A,z):
    R=[regularize(T,z) for T in A]
    if any(v<0 for v,_ in R):return None
    return [t for v,t in R if not v]

def main():
    H,A,nz=pull()
    print('full exact rational identity',H['support'],nz,'nonzero coefficients over all 252',flush=True)
    ROOT=set();fstats=Counter()
    for i,T in enumerate(A):
        for k,r in enumerate(T):
            z=None
            for v in r:
                if not v:continue
                ROOT|=rts(v.denom)
                z=v.numer if z is None else z.gcd(v.numer)
            if z is not None:ROOT|=rts(z)
    print('vanishing or pole candidates',sorted(ROOT),'infinity',flush=True)
    cand=sorted(ROOT|{Q(j,k) for k in range(1,10) for j in range(-18,37)})
    O=[];best=None;bd=Counter()
    for u0 in [*cand,None]:
        if u0 in ROOT or u0 is None:
            T=sc(A,u0)
        else:
            c=K.domain.convert(Q(u0))
            T=[[[Q(str(v.numer.evaluate(0,c)/v.denom.evaluate(0,c))) for v in f] for f in t] for t in A]
        if T is None:
            if u0 in ROOT or u0 is None:O.append(dict(t=str(u0),pole=True))
            continue
        s,rr=score(T);bd[s]+=1
        if u0 in ROOT or u0 is None or (s[1]==0 and (best is None or s<=best or u0 in (0,-4,4,-8))):
            if s[1]==0:best=s if best is None else min(s,best)
            o=dict(parameter='infinity' if u0 is None else str(u0),score=s,denom_weights=rr)
            print(o,flush=True);O.append(o)
    out=dict(sha=H['source_sha'],all_exact=True,support=H['support'],pole_or_vanishing_candidates=list(map(str,sorted(ROOT))),curve_factors=fstr(A),
             coefficient_check_count=252,nonzero=nz,scout_results=O,score_histogram={str(k):v for k,v in bd.items()})
    Path('packet_313_dirty_nonflip_family_result.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
