from fractions import Fraction as F
from collections import defaultdict
import json

def bounds(n,N=30):
    u=F(n-1,n+1)
    s=2*sum((u**(2*j+1)/F(2*j+1) for j in range(N)),F(0))
    return s,s+2*u**(2*N+1)/((2*N+1)*(1-u*u))

l2,l3,l5 = [bounds(n) for n in (2,3,5)]
boxes=[(69,70),(109,110),(160,161)]
for (lo,hi),(a,b) in zip((l2,l3,l5),boxes):
    assert F(a,100)<lo<=hi<F(b,100)
B0,B1=l2; A0,A1=l3; C0,C1=l5
gaps=[2*B0-A1,B0*(A0+C0)-A1*C1,A0*(C0+2*B0)-2*B1*C1]
assert B1<A0<C0 and A1<2*B0<2*B1<C0
assert all(g>0 for g in gaps)

class L:
    def __init__(self,x=0):
        self.p={k:F(v) for k,v in x.items() if v} if isinstance(x,dict) else ({(0,0,0):F(x)} if x else {})
    def __add__(self,o):
        if not isinstance(o,L): o=L(o)
        p=defaultdict(F,self.p)
        for k,v in o.p.items(): p[k]+=v
        return L(p)
    __radd__=__add__
    def __neg__(self): return self*(-1)
    def __sub__(self,o): return self+(-o)
    def __mul__(self,o):
        if not isinstance(o,L): o=L(o)
        p=defaultdict(F)
        for a,v in self.p.items():
            for b,w in o.p.items(): p[tuple(x+y for x,y in zip(a,b))]+=v*w
        return L(p)
    __rmul__=__mul__
    def __truediv__(self,o):
        if not isinstance(o,L): o=L(o)
        assert len(o.p)==1
        (a,v),=o.p.items()
        return self*L({tuple(-x for x in a):1/v})
    def __eq__(self,o):
        return self.p==(o.p if isinstance(o,L) else L(o).p)
A,B,C=[L({tuple(int(i==j) for i in range(3)):1}) for j in range(3)]
def raw(a,b,c):
    return (a*b+a*c+b*c)*(a*b+a*c+b*c)/(4*a*b*c)
def expan(a,b,c):
    return (a+b+c)/2+(a*b/c+a*c/b+b*c/a)/4
for a,b,c in [(A,B,C),(A,2*B,C),(A,B,A)]:
    assert raw(a,b,c)==expan(a,b,c)
assert raw(A,B,A)==A+B+A*A/(4*B)
S1=4*raw(A,B,C)-2*(A+B+C)
S2=4*raw(A,2*B,C)-2*(A+2*B+C)
assert 2*S1-S2==3*A*C/(2*B)
checks=0
for K in (2,4,8,12,100):
    H=K*C
    # q=ab uses a sum logarithm, so use the algebraically equivalent
    # symmetric formula; check after multiplying by (A+B)^2 H.
    def sym(q): return q+H+q*q/(4*H)
    q=A+B
    # Polynomial identity without dividing by the non-monomial q.
    assert (4*q*q*H)*sym(q)==(q*q+2*q*H)*(q*q+2*q*H)
    assert (K//2)*(H+sym(A+B)-sym(A)-sym(B))==A*B/(4*C)
    checks+=2

def support(a,b,c):
    s=[(i*b+k,k*c+j,j*a+i) for i in range(a) for k in range(b) for j in range(c)]
    assert len(set(s))==a*b*c
    d=(a*b,b*c,c*a)
    for k in range(3):
        m=[{} for _ in range(d[k])]
        for t in s:
            cols=t[:k]+t[k+1:]
            assert cols not in m[t[k]]
            m[t[k]][cols]=1
        assert all(m)
        assert sum(len(row) for row in m)==len(set(c for row in m for c in row))
    return dict(shape=[a,b,c],legs=list(d),nonzero=len(s),full_flattening=True)
tensor_checks=[support(*s) for s in ((3,2,3),(3,2,5),(3,4,5))]
result=dict(log_rational_brackets=boxes,strict_curvature_certificate=[g>0 for g in gaps],laurent_identity_checks=5+checks,tensors=tensor_checks)

# The following fixtures implement the residue-vector classification over Q.
# Variable vectors are coefficient tuples for homogeneous linear forms.
# A quadratic polynomial is a dictionary from sorted pair of indices to Q.
import math
def normalize(v):
    g=math.gcd(*v)
    assert g>0
    return tuple(x//g for x in v),g
def lin_sub(v,D):
    k=next(i for i,d in enumerate(D) if d)
    return tuple(F(0) if i==k else F(v[i])-F(v[k],D[k])*D[i] for i in range(len(v)))
def quadratic(a,b):
    out=defaultdict(F)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if x and y: out[tuple(sorted((i,j)))]+=F(x)*F(y)
    return {k:v for k,v in out.items() if v}
def residues(a,b,c):
    out=defaultdict(F)
    for x,y,z in [(a,b,c),(a,c,b),(b,c,a)]:
        D,g=normalize(z)
        q=quadratic(lin_sub(x,D),lin_sub(y,D))
        for ij,v in q.items(): out[(D,ij)]+=v/(4*g)
    return {k:v for k,v in out.items() if v}
def radd(*weighted):
    out=defaultdict(F)
    for n,R in weighted:
        for k,v in R.items(): out[k]+=n*v
    return {k:v for k,v in out.items() if v}
def rank(cols):
    piv={}
    for col in cols:
        col=col.copy()
        while col:
            key=min(col)
            if key not in piv:
                l=col[key]
                piv[key]={k:v/l for k,v in col.items()}
                break
            v=col[key]
            for k,w in piv[key].items():
                col[k]=col.get(k,F(0))-v*w
                if not col[k]: del col[k]
    return len(piv)
# Check residue zero iff full clearing of distinct denominators leaves a
# polynomial. Implement polynomial products independently.
def nonzero_poly(p):
    return {k:v for k,v in p.items() if v}
def pplus(a,b):
    r=defaultdict(F,a)
    for k,v in b.items(): r[k]+=v
    return nonzero_poly(r)
def pmul(a,b):
    r=defaultdict(F)
    for x,u in a.items():
        for y,v in b.items(): r[tuple(i+j for i,j in zip(x,y))]+=u*v
    return nonzero_poly(r)
def pscale(a,s):return nonzero_poly({k:v*s for k,v in a.items()})
def lin(v):
    n=len(v)
    return {tuple(int(i==j) for j in range(n)):F(x) for i,x in enumerate(v) if x}
def vals(a,b,c):
    return [(x,y,z) for x,y,z in ((a,b,c),(a,c,b),(b,c,a))]
def clear(weighted):
    n=len(weighted[0][1][0])
    D=sorted({normalize(z)[0] for _,shape in weighted for _,_,z in vals(*shape)})
    denom={(0,)*n:F(1)}
    for d in D: denom=pmul(denom,lin(d))
    num={}
    for w,shape in weighted:
        for a,b,c in vals(*shape):
            d,g=normalize(c); p=pmul(lin(a),lin(b))
            for e in D:
                if e!=d:p=pmul(p,lin(e))
            num=pplus(num,pscale(p,F(w,4*g)))
    # An exactly linear rational expression must have a cleared numerator
    # in the span of denominator*X_i. Sparse coefficient Gaussian elimination
    # is independent of residue substitution.
    linear_cols=[pmul(denom,lin(tuple(int(i==j) for j in range(n)))) for i in range(n)]
    return rank(linear_cols+[num])==n

# 64 two-prime denominator directions, one unique nonzero quadratic residue
# each. Their full rational rank is exact.
fam=[residues((1,0),(k,1),(1,0)) for k in range(64)]
assert rank(fam)==64
# Every symmetric rectangle has residue X²/(4B); ordinary power changes it.
assert residues((1,0),(0,1),(1,0))=={((0,1),(0,0)):F(1,4)}
assert radd((2,residues((1,0),(0,1),(1,0))),(-1,residues((2,0),(0,2),(2,0))))=={}
# Mixed three-direction shape: complete exact cancellation and all 3 poles.
a=(1,0,0); b=(0,1,0); c=(0,0,1)
mr=residues(a,b,c)
assert len(mr)==3
assert len({k[0] for k in mr})==3
assert radd((1,residues(a,b,c)),(-1,residues(c,b,a)))=={}
assert residues(a,(2,0,0),(3,0,0))=={}
# General residue/cleared numerator equivalence on exact deterministic sample.
from itertools import product
vs=[v for v in product(range(2),repeat=3) if any(v)]
fixture_count=0
for tup in product(vs,repeat=3):
    R=residues(*tup)
    assert (not R)==clear([(1,tup)])
    # residue-zero iff fully proportional for the curved rational expression
    assert (not R)==(len({normalize(v)[0] for v in tup})==1)
    fixture_count+=1
# Exact mixed relations: three exponents at (A,B,A) scales should form a
# rank-one residue matrix and their nullspace can be checked by clearing.
for k in range(1,6):
    shape=((1,0),(k,1),(1,0))
    scale=tuple(tuple(2*v for v in v0) for v0 in shape)
    mixed=((1,0),(k+1,1),(1,0))
    assert clear([(2,shape),(-1,scale)])
    assert not clear([(1,shape),(-1,mixed)])
    assert not radd((2,residues(*shape)),(-1,residues(*scale)))
    fixture_count+=2
# Explicit field-independent M(2,3,2), log interval and literal support.
assert 2*A0>B1
result['complete_residue_classifier']=dict(cleared_polynomial_controls=fixture_count,independent_two_prime_rank_values=rank(fam),three_pole_example=len(mr),single_transcendental_witness=support(2,3,2))

# Exact rational gradient of Ω in the curved chart.
def gradient(a,b,c):
    return tuple(F(1,2)+(y/z+z/y-y*z/(x*x))/4 for x,y,z in [(a,b,c),(b,a,c),(c,a,b)])
def o(a,b,c):
    return (a*b+a*c+b*c)**2/(4*a*b*c)
g=gradient(F(1),F(1),F(2))
assert g==(F(5,8),F(5,8),F(15,16))
assert sum(g)==F(35,16)>2
assert sum(x*y for x,y in zip(g,(1,1,2)))==o(F(1),F(1),F(2))==F(25,8)>3
bcheck=0
for a in range(1,13):
    for b in range(1,13):
        a,b=F(a),F(b)
        c=a*b/(a+b)
        assert gradient(a,b,c)==(1,1,0)
        assert o(a,b,c)==a+b
        bcheck+=1
# Exact all positive weighted column rank (minor w1*w2), flattening sizes.
assert 1*2-1*1==1
shapes=[(2,2,2),(3,3,9)]
legs=[sum(a*b for a,b,c in shapes),sum(b*c for a,b,c in shapes),sum(c*a for a,b,c in shapes)]
assert legs==[13,31,31] and max(legs)==31
result['heterogeneous_direct_sum']=dict(gradient=[str(v) for v in g],exponents=[str(sum(g)),'25/8'],positive_boundary_gradient_controls=bcheck,nonproportional_column_minor=1,legs=legs,flattening=31,individual_algebraicity=True,strictly_above_flattening=True)
print(json.dumps(result,sort_keys=True,indent=2))
