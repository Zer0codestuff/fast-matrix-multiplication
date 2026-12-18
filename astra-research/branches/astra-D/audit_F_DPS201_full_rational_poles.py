"""Specialize projective products, not individual gauges, at the three exceptional parameters."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import Counter
import json,math
from audit_F_DPS201_reparam_local_diagonal import K,u,x,ff,zero,one,mul
from audit_F_DPS201_full_rational_family import canon6
from audit_F_DPS201_punctured_strassen import counts,rnorm

def val(f,z):
    if not f:return 999,Q(0)
    if z is None:
        return f.denom.degree()-f.numer.degree(),Q(str(f.numer.LC/f.denom.LC))
    zq=K.domain.convert(Q(z))
    p=(u-K(Q(z))).numer.monic()
    def V(a):
        e=0
        while not a.evaluate(0,zq):
            a,r=divmod(a,p);assert not r;e+=1
        return e,a.evaluate(0,zq)
    a,c=V(f.numer);b,d=V(f.denom)
    return a-b,Q(str(c/d))
def regularize(T,z):
    out=[]
    for A in T:
        Y=[val(a,z) for a in A]
        m=min(v for v,_ in Y)
        out.append((m,[c if v==m else Q(0) for v,c in Y]))
    return sum(a for a,f in out),[b for a,b in out]

def rec(A):
    return [ [(j,q) for j,q in enumerate(v) if q] for v in A ]
def make_loc(Z,G,z,m):
    def eps(f,e):
        if not e:return f
        return f*(u-K(Q(z)))**e if z is not None else f/u**e
    X=[]
    for U in Z:
        A=[]
        for k,r in enumerate(U):
            w=[K(Q(c)) for c in r]
            a=[]
            for row in G[k]:
                v=zero
                for j,q in enumerate(row):
                    if q and w[j]:
                        e=-m[k]*(j//2)+m[(k+1)%3]*(j%2)
                        v+=eps(q,e)*w[j]
                a.append(v)
            A.append(a)
        X.append(regularize(A,z))
    return X

def run():
    data=json.load(open('audit_F_DPS201_reparam_exact_result.json'))
    V=[[[ff(t) for t in f] for f in q] for i,q in enumerate(data['recovered_factors']) if i not in data['local_inds']]
    Q0=json.load(open('audit_F_DPS201_reparam_local_diagonal_result.json'))
    G=[[[ff(c) for c in r] for r in a] for a in Q0['ambient_from_canonical']]
    M=[Q(int(z)) for z in json.load(open('../astra-F/rank48-public/4x4x4_48_201_residual_8cube.json'))['residual']]
    ex=[Q(-3,4),Q(3,8),Q(3,2),None]
    O=[]
    for z in ex:
        A=[regularize(T,z) for T in V]
        vals=[a for a,_ in A];print('outer valuations',z,vals,flush=True)
        o=dict(parameter=str(z) if z is not None else 'infinity',outer_valuations=vals)
        if any(a<0 for a,_ in A):
            O.append(o);continue
        X=[a for w,a in A if not w]
        b0=Counter();win=None
        for j,B in canon6():
            for m in product(range(-3,4),repeat=3):
                Y=make_loc(B,G,z,m)
                ms=tuple(w for w,_ in Y);b0[min(ms)]+=1
                if any(w<0 for w in ms):continue
                F=X+[a for w,a in Y if not w]
                assert counts(F,8)==M
                k=sum(rnorm(a)[0].denominator!=1 for a in F)
                s=len(F),k
                if win is None or s<win['rank_dirty']:
                    win=dict(rank_dirty=s,parameter=o['parameter'],torus_exponents=m,deleted_strassen_term=j,
                        factors=[[[str(x) for x in v] for v in a] for a in F])
                    print('special finite curve',o['parameter'],s,flush=True)
                    if len(F)<=16 and not k:break
            if win is not None and win['rank_dirty'][0]<=16 and not win['rank_dirty'][1]:break
        o['local_valuation_screen']={str(k):v for k,v in b0.items()}
        o['best_finite']=win;O.append(o)
        Path('audit_F_DPS201_full_rational_poles_result.json').write_text(json.dumps(O,indent=2)+'\n')
    Path('audit_F_DPS201_full_rational_poles_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
