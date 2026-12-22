#!/usr/bin/env python3
from pathlib import Path
from itertools import product,permutations
from fractions import Fraction as Q
import contextlib,io,json,gzip
P=Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
    from F609_radix_lookahead_verify import ld
def load(p):
    t=[]
    with gzip.open(p,'rt') as f:
        assert f.readline().strip()=='FMMQ1 3 3 3 23'
        for ln in f:
            a=list(map(int,ln.split())); w=Q(*a[:2]);j=2;row=[]
            for g in range(3):
                n=a[j];j+=1;r=[0]*9
                for _ in range(n):r[a[j]]=a[j+1];j+=2
                row.append(tuple(w*x for x in r) if g==0 else tuple(r))
            assert j==len(a);t.append(tuple(row))
    assert len(t)==23
    def coeff(s):
        D={}
        for U,V,W in s:
            for (i,u),(j,v),(k,w) in product(*[[(i,v) for i,v in enumerate(f) if v] for f in (U,V,W)]):
                z=(i,j,k);D[z]=D.get(z,0)+u*v*w
        return {k:v for k,v in D.items() if v}
    D=coeff(t)
    ideal={(3*i+k,3*k+j,3*j+i):1 for i,k,j in product(range(3),repeat=3)}
    if D!=ideal:
        t=[(u,v,tuple(w[3*i+j] for j,i in product(range(3),repeat=2))) for u,v,w in t]
        assert coeff(t)==ideal,p
    return t
def proj(x):
    p=next(y for y in x if y)
    return tuple(Q(y)/p for y in x)
def rk1(f):
    i,j=divmod(next(k for k,a in enumerate(f) if a),3)
    u=tuple(f[k*3+j] for k in range(3));l=tuple(f[i*3+k] for k in range(3))
    if any(f[k*3+h]*f[i*3+j]!=u[k]*l[h] for k in range(3) for h in range(3)):return None
    return proj(u),proj(l)
def hist(t):
    fac=[[rk1(r[g]) for r in t] for g in range(3)]
    choice=[]
    for g in range(3):
        U={None:0};L={None:0}
        for i,p in enumerate(fac[g]):
            if p is not None:U[p[0]]=U.get(p[0],0)|(1<<i)
        for i,p in enumerate(fac[(g-1)%3]):
            if p is not None:L[p[1]]=L.get(p[1],0)|(1<<i)
        choice.append([(mu,ml) for u,mu in U.items() for l,ml in L.items()
                       if u is None or l is None or sum(a*b for a,b in zip(u,l))==0])
    H=set();A=(1<<23)-1
    for (u,l),(v,m),(w,n) in product(*choice):
        a,b,c=u&m,v&n,w&l
        H.add(tuple((x&y&z).bit_count() for x,y,z in product((A^a,a),(A^b,b),(A^c,c))))
    return H
def adapt(H):
    import numpy as np
    H=np.array(sorted(H),dtype=np.int16)
    M=np.array([[[h[g] if not g&q else 0 for g in range(8)] for q in range(8)] for h in H],dtype=np.int16)
    w=np.ones(8)
    for k in range(1000):
        v=np.min(M@w,axis=0);w=v/v[0]
    idx=np.argmin(M@w,axis=0)
    return dict(base=float(np.min(M@w,axis=0)[0]),weight=w.tolist(),
                policy=[H[i].tolist() for i in idx],histogram=H.tolist())
def sym(H):
    def remask(m,r):return sum(((m>>(2-g))&1)<<(2-r[g]) for g in range(3))
    return {tuple(h[remask(g,r)] for g in range(8)) for h in H for r in permutations(range(3))}
s0=sym(hist(ld));S=set(s0);B={};errors={}
for p in sorted(P.glob('3x3x3_m23_Q*.gz')):
    try:H=sym(hist(load(p)))
    except (AssertionError,ValueError) as e:
        errors[p.name]=str(e);continue
    for h in H-s0:B.setdefault(h,[]).append(p.name)
    S.update(H)
S.add((18,3,3,0,3,0,0,0))
R=adapt(S)
d=dict(positive={str(k):v for k,v in B.items()},errors=errors,matched=R,source_file_count=len(list(P.glob('3x3x3_m23_Q*.gz'))))
(P/'F613_TERNARY_LOCAL_CATALOGUE_FALSIFICATION.json').write_text(json.dumps(d,indent=1)+'\n')
print(d['source_file_count'],len(errors),len(B),R['base'],R['policy'])
