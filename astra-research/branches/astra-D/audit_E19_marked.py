"""Independent sum-fill, cancellation-free check of marked E19 and pivot compatibility."""
from pathlib import Path
from itertools import product
from functools import lru_cache as memo
from collections import defaultdict, Counter
import json,math
import sympy as sp
import audit_E_pairmerge_symbolic as A
from audit_E_partial_C17 import S,E,D,tagify
d0=json.load(open(E/'marked-symbolic-relations.json'))
X=(D/'audit_E27_global_symbolic_result.json')
X0=json.load(X.open())
E16=json.load(open(E/'partial-a2-merge-certificate-e12.json'))
E12=json.load(open(E/'five-cut-symbolic-relations.json'))
def tag(t):return t[0],tuple(t[1]),t[2]
def full(t):
    typ,u,k=t
    if typ=='triangle_cube':
        def enc(v):
            d={};return tuple('X' if i<0 else 'L' if i==5 else 'f'+str(i) if i<5 else 'v'+str(d.setdefault(i,len(d))) for i in v)
        return S.decode((typ,min(enc(u[i:]+u[:i]) for i in range(len(u))),(k,)))
    return (typ,S.collapse(u),k)
def proj(t):
    return tag(t)
order={r['factor']:(tag(r['pivot']),{tag(k):S.K.from_expr(sp.sympify(v)) for k,v in r['relation']}) for r in E12 if 'relation' in r}
dead=A.prior|{proj(r['dst']) for r in E16['steps'] if r['valid']}|{tag(tuple(X0['pivot']))}
piv=[tag(row['pivot']) for row in d0];assert len(piv)==len(set(piv))==2
P=7
@memo(None)
def terms(ax,t,u,v):
    x=S.co(6,ax,t,u,v)
    k,r=order[ax]
    w=r.get(full(t))
    return x-w*S.co(6,ax,k,u,v) if w else x
def f(a,r):return math.prod(a-i for i in range(r))
def visible(ax):
    F=S.row_options(ax,5)
    if ax==2:F=[q for q in F if q!=(0,2)]
    return F+list(product(range(2),range(6,7+P)))
@memo(None)
def canon(uv):
    z={};return tuple((a,k if k<7 else z.setdefault(k,7+len(z))) for a,k in uv)
@memo(None)
def nz(ax,t):
    R=[]
    for u,v in product(visible(ax),visible((ax+1)%3)):
        q=terms(ax,t,u,v)
        if q:R.append((u,v,q))
    return R
def col(t):
    a=set(i for i in t[1] if i>=7);n=len(a);W=defaultdict(lambda:S.zero)
    assert 6 in t[1]
    for u,v,x in nz(2,t):
        for p,q,y in nz(0,t):
            coords=(u,v,p,q)
            B={k for _,k in coords if k>=7}
            g=len(B);k=len(B-a);inter=len(B&a)
            assert k==g-inter
            mult=S.K(f(S.m-1-g,n-inter))/f(P-n,k)
            W[canon(coords)]+=mult*x*y
    return {k:x for k,x in W.items() if x}
def check():
    out=[]
    for r in d0:
        t=tag(r['pivot']);tags={tag(k):int(v) for k,v in r['relation']}
        assert all(w in (-1,1) and 6 in x[1] for x,w in tags.items())
        assert not any(x!=t and x in tags for x in piv)
        assert not {full(i) for i in tags}&dead
        Z=defaultdict(lambda:S.zero)
        for k,w in tags.items():
            for e,v in col(k).items():Z[e]+=S.K(w)*v
        assert not any(Z.values())
        out.append(dict(pivot=t,checked_coordinate_orbits=len(Z),support=len(tags),all_fixed_pivot_conflicts=False,
            dead_tag_intersection=False,coefficient_values=dict(Counter(tags.values()))))
        print(out[-1],flush=True)
    obj=dict(sum_formal_no_m_denominator=True,domains='integer d>=6; mark identities used only for m>=1',
        rank_bound='R(2d)-48d-3',steps=out)
    (D/'audit_E19_marked_result.json').write_text(json.dumps(obj,indent=2)+'\n')
if __name__=='__main__':check()
