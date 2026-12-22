#!/usr/bin/env python3
from pathlib import Path
from fractions import Fraction as Q
from itertools import product, permutations
from math import log,sqrt
import contextlib,io,json,gzip
p=Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
 from F593_materialize_stride2_masks import make
def check(b,terms,markers=None):
    e=0
    for a,B,c in product(range(b*b),repeat=3):
        i,k=divmod(a,b);l,j=divmod(B,b);J,I=divmod(c,b)
        target=int(i==I and k==l and j==J and (markers is None or all(d!=f for d,f in zip((a,B,c),markers))))
        assert sum(u[a]*v[B]*w[c] for u,v,w in terms)==target,(b,a,B,c)
        e+=1
    return e
def ladder():
    out=[]
    with gzip.open(p/'3x3x3_m23_Q_F135-Laderman23.txt.gz','rt') as f:
        assert f.readline().strip()=='FMMQ1 3 3 3 23'
        for ln in f:
            a=list(map(int,ln.split())); w=Q(*a[:2]);j=2;row=[]
            for g in range(3):
                n=a[j];j+=1;r=[0]*9
                for _ in range(n):r[a[j]]=a[j+1];j+=2
                row.append(tuple(w*x for x in r) if g==0 else tuple(r))
            assert j==len(a);out.append(tuple(row))
    t=out
    try:check(3,t)
    except AssertionError:
        t=[(u,v,tuple(w[3*i+j] for j,i in product(range(3),repeat=2))) for u,v,w in out]
        check(3,t)
    P=(2,0,1)
    return [tuple(tuple(f[3*P[i]+P[j]] for i,j in product(range(3),repeat=2)) for f in r) for r in t]
def tree_square():
    t=make(1)
    def sq(v,w):
        return tuple(v[2*(i//2)+j//2]*w[2*(i%2)+j%2] for i,j in product(range(4),repeat=2))
    return [tuple(sq(v,w) for v,w in zip(x,y)) for x,y in product(t,repeat=2)]
def check_exposed(b,t):
    types=[]
    for r in t:
        flags=[all(i==0 or a==0 for i,a in enumerate(f)) for f in r]
        types.append(flags)
    assert types.count([True]*3)==1 and types.count([False]*3)==len(t)-1
    return types.index([True]*3)
def classical(b,markers):
    unit=[tuple(int(i==j) for j in range(b*b)) for i in range(b*b)]
    coords=[(b*i+k,b*k+j,b*j+i) for i,k,j in product(range(b),repeat=3)]
    return [tuple(unit[z] for z in f) for f in coords if all(a!=c for a,c in zip(f,markers))]
ld=ladder()
sq=tree_square()
f593=json.loads((p/'F593_HYBRID_STRIDE2_FMMQ.json').read_text())['phases'][0]
st4=[]
for term in f593:
    z=[]
    for fac in term:
        f=[0]*16
        for i,v in fac:f[i]=Q(v)
        z.append(tuple(f))
    st4.append(tuple(z))
out=[]
for b,t,markers,small in ((3,ld,(0,6,8),classical(3,(0,6,8))),(4,sq,(0,12,15),st4)):
    R=len(t);T=len(small)
    assert T<R and all(f[m]==0 for r in small for f,m in zip(r,markers))
    exact=check(b,t)+check(b,small,markers)
    exposed=check_exposed(b,t)
    r=(R-1+sqrt((R-1)**2+4*T))/2
    out.append({'radix':b,'full_terms':R,'saturation_terms':T,'exposed_slot':exposed,'exact_Brent_eq':exact,
                'radix_exponent_L2':log(r,b),'full_stencil_exponent':log(R,b)})
print(json.dumps(out,indent=2))
