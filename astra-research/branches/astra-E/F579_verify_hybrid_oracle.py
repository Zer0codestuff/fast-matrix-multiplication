from fractions import Fraction as Q
from functools import lru_cache
from math import lcm,ceil
import json

def feasible(rows,n):
    """Exact Fourier-Motzkin; each tuple is (left coefficients..., right)."""
    rows=set(rows)
    for k in range(n-1,-1,-1):
        keep,p,nm=set(),[],[]
        for r in rows:
            if r[k]>0: p.append(r)
            elif r[k]<0: nm.append(r)
            else: keep.add(r)
        for u in p:
            for v in nm:
                keep.add(tuple(-v[k]*a+u[k]*b for a,b in zip(u,v)))
        rows=set()
        for r in keep:
            if all(a==0 for a in r[:-1]):
                if r[-1]<0:return False
            else:
                z=next(abs(a) for a in r[:-1] if a)
                rows.add(tuple(a/z for a in r))
    return True

def bounded_mask(rows):
    n=len(rows)
    legal=[r for row in rows for r in row]
    D=lcm(*(x.denominator for r in legal for x in r))
    R=max([2]+[ceil(sum(r)) for r in legal])
    lam=1+Q(1,2*D**n*n*(2*R)**(n-1))
    u=[tuple(Q(int(i==j)) for j in range(n)) for i in range(n)]
    homogeneous=[tuple(-a for a in ui)+(Q(0),) for ui in u]
    for i,rs in enumerate(rows):
        for r in rs:
            homogeneous.append(tuple(a-b/lam for a,b in zip(u[i],r))+(Q(0),))
    return tuple(not feasible(homogeneous+[u[i]+(Q(1),),tuple(-a for a in u[i])+(Q(-1),)],n)
                 for i in range(n))

# (tuples of (child phase, micro base-power shift, multiplicity), macro triples)
oneway = (((((0,1,6),),((1,2,Q(8)),)),),
          ((((1,1,7),),()),))
hybrid = (((((0,1,6),),((1,2,Q(8)),)),),
          ((((1,1,6),),((0,2,Q(8)),)),))

def oracle(spec):
    @lru_cache(None)
    def decide(theta):
        if theta>=8: return tuple(True for _ in spec)
        if theta<4: return tuple(False for _ in spec)
        rows=[]
        for phase in spec:
            a=[]
            for micro,macro in phase:
                if not all(decide(theta**m/P)[t] for t,m,P in macro):
                    continue
                r=[Q(0)]*len(spec)
                for t,k,v in micro:r[t]+=v*theta**(-k)
                a.append(tuple(r))
            rows.append(tuple(a))
        return bounded_mask(rows)
    return decide

tests=[
 ((((Q(0),Q(2)),),((Q(1,4),Q(0)),)),(True,True)),
 ((((Q(1),Q(0)),),((Q(0),Q(2)),)),(True,False)),
 ((((Q(1),Q(1)),),((Q(0),Q(2)),)),(False,False)),
 ((((Q(1),Q(0)),),()),(True,False)),
 ((),()),
]
for a,b in tests:
    if a: assert bounded_mask(a)==b,(a,b,bounded_mask(a))
o=oracle(oneway);h=oracle(hybrid)
for i in range(390,812):
    theta=Q(i,100)
    assert o(theta)==(theta**2>=56, theta>=7),(theta,o(theta))
    assert h(theta)==(theta>=8,theta>=8),(theta,h(theta))
print(json.dumps({'grid_rational_thresholds_checked':422,
                  'feedback_boundary':8,'plain_strassen_boundary':7,
                  'one_way_boundary_squared':56,
                  'special_row_matrix_tests':len(tests)-1,
                  'one_way_memo':str(o.cache_info()),
                  'cyclic_memo':str(h.cache_info())},indent=2))
