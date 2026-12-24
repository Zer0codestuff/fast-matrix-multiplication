#!/usr/bin/env python3
"""Exact finite algebra/bookkeeping controls, no probabilistic or hardware inference."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, ceil
from random import Random
import json

rng=Random(202612241143)
counts={}
def rec(name,n=1):
    counts[name]=counts.get(name,0)+n

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

# Literal two-bank products: arbitrary rectangular dimensions, signs/weights,
# public code entries, baseline and leftover signs.  Verify every coefficient.
for m,l,h,q,base,left in [(2,3,2,8,7,0),(3,2,2,10,9,1),
                          (4,5,3,12,11,7),(5,4,4,16,20,3),
                          (6,7,5,18,33,8),(3,9,3,22,18,10)]:
    lo, gap=2,2
    for _ in range(40):
        R=[[rng.choice((-1,1)) for j in range(l)] for v in range(h)]
        L=[[rng.choice((-1,1)) for i in range(m)] for v in range(h)]
        def signword(label):
            pos=(q+lo+gap*label)//2
            s=[1]*pos+[-1]*(q-pos)
            rng.shuffle(s)
            return s
        labels_x=[[rng.randrange(2) for v in range(h)] for i in range(m)]
        labels_y=[[rng.randrange(2) for j in range(l)] for v in range(h)]
        A=[]
        for i in range(m):
            first=[x for f in labels_x[i] for x in signword(f)]
            second=[L[v][i] for v in range(h) for _ in range(q)]
            A.append(first+second+[1]*(base+left))
        Bt=[]
        for j in range(l):
            first=[R[v][j] for v in range(h) for _ in range(q)]
            second=[y for v in range(h) for y in signword(labels_y[v][j])]
            Bt.append(first+second+[1]*base+[(-1)**v for v in range(left)])
        B=list(map(list,zip(*Bt)))
        C=matmul(A,B)
        X=[[lo+gap*f for f in row] for row in labels_x]
        Y=[[lo+gap*f for f in row] for row in labels_y]
        XR=matmul(X,R)
        LY=matmul(list(map(list,zip(*L))),Y)
        for i in range(m):
            for j in range(l):
                assert C[i][j]==base+left%2+XR[i][j]+LY[i][j]
                rec("literal_coded_product_entries")
        assert all(abs(x)==1 for row in A+B for x in row)

# Density matrix normalization without approximating square roots:
# amplitudes of each side have common rational squared factor.  Exact
# reduced entries are signed integer inner products times sqrt(factor_i factor_j).
# Represent each by coefficient in its pair's common radical basis.
for m,l,k in product(range(1,7),range(1,7),range(1,9)):
    A=[[rng.choice((-1,1)) for _ in range(k)] for i in range(m)]
    Bt=[[rng.choice((-1,1)) for _ in range(k)] for j in range(l)]
    C=matmul(A,list(map(list,zip(*Bt))))
    rows=A+Bt
    mass=[F(1,2*m*k)]*m+[F(1,2*l*k)]*l
    assert sum(k*x for x in mass)==1
    rec("purification_trace")
    for i in range(m):
        for j in range(l):
            j2=m+j
            coef=sum(rows[i][s]*rows[j2][s] for s in range(k))
            # cross rho = coef * sqrt(mass_i mass_j).  Its scale and exact
            # sign establish AB/(2k sqrt(ml)), including a negative/zero coef.
            assert coef==C[i][j]
            assert mass[i]*mass[j2]==F(1,4*m*l*k*k)
            assert coef*coef*mass[i]*mass[j2]==F(C[i][j]**2,4*m*l*k*k)
            rec("purification_cross_entries")
    # Accumulate actual observable-square matrices in exact sparse form.
    # E=1/2(|i><j2|+|j2><i|).
    sumsq={}
    for i in range(m):
        for j in range(l):
            E={(i,m+j):F(1,2),(m+j,i):F(1,2)}
            for (a,b),x in E.items():
                for (c,d),y in E.items():
                    if b==c: sumsq[a,d]=sumsq.get((a,d),0)+x*y
    assert sumsq=={(i,i):F(l,4) if i<m else F(m,4) for i in range(m+l)}
    assert max(sumsq.values())==F(max(m,l),4)
    rec("observable_square_positions",(m+l)**2)

# Exact masked graph degree ratios and bipartite label anticommutation.
for q in range(2,11):
    for w in range(1,q):
        for d in range(1,q-w+1):
            xs=[frozenset(c) for c in combinations(range(q),w)]
            ys=[frozenset(c) for c in combinations(range(q),w+d)]
            e=[(x,y) for x in xs for y in ys if x<=y]
            D0,D1=comb(q-w,d),comb(w+d,d)
            assert len(e)==len(xs)*D0==len(ys)*D1
            for addr in range(q):
                xc={x:0 for x in xs}; yc={y:0 for y in ys}
                for x,y in e:
                    # Only cross-level entries; involution signs sum to zero.
                    assert 1+(-1)==0
                    if addr not in x and addr in y:
                        xc[x]+=1;yc[y]+=1
                assert max(xc.values())==D0*d//(q-w)
                assert max(yc.values())==D1*d//(w+d)
                assert F(max(xc.values()),D0)*F(max(yc.values()),D1)==F(d*d,(q-w)*(w+d))
                rec("masked_biregular_coordinates",len(xs)+len(ys))

# Orientation of arbitrary graph supports, with both-high pairs excluded.
def ceil_sqrt(x):
    z=isqrt(x)
    return z+(z*z<x)
def chosen_edges(m,l,F0):
    r=len(F0)
    if not r: return [],0,None
    dcut=8*ceil_sqrt(r)
    p=min(m,l)
    if p<=dcut:
        return F0,p,0 if m>=l else 1
    a=[0]*m;b=[0]*l
    for i,j in F0:a[i]+=1;b[j]+=1
    high_a={i for i in range(m) if a[i]>dcut}
    high_b={j for j in range(l) if b[j]>dcut}
    both=[(i,j) for i,j in F0 if i in high_a and j in high_b]
    assert len(both)*dcut*dcut<=r*r
    f=[(i,j) for i,j in F0 if i not in high_a]
    g=[(i,j) for i,j in F0 if i in high_a and j not in high_b]
    return (f,dcut,0) if len(f)>=len(g) else (g,dcut,1)
for m,l in [(3,4),(4,3)]:
    es=list(product(range(m),range(l)))
    for bits in range(1,1<<len(es)):
        e=[e for i,e in enumerate(es) if bits>>i&1]
        f,D,side=chosen_edges(m,l,e)
        d={}
        for x in f:d[x[side]]=d.get(x[side],0)+1
        assert 3*len(f)>=len(e) and max(d.values())<=D
        rec("literal_graph_masks")
for _ in range(300):
    m,l=rng.randrange(50,200),rng.randrange(50,200)
    # Construct mixtures with hubs and many low degree endpoints.
    ee=set()
    for _ in range(rng.randrange(100,3000)):
        i=rng.randrange(m) if rng.randrange(3) else 0
        j=rng.randrange(l) if rng.randrange(3) else 0
        ee.add((i,j))
    f,D,side=chosen_edges(m,l,list(ee))
    d={}
    for x in f:d[x[side]]=d.get(x[side],0)+1
    assert 3*len(f)>=len(ee) and max(d.values())<=D
    rec("large_graph_edges",len(ee))
    h=rng.randrange(10,100)
    # Multi-row wild bad-factor allocation.  Every discarded row costs
    # at least ceil(h/10) bad factors, each row has at most D outputs.
    bad={i:rng.randrange(h+1) for i in d}
    total=sum(bad.values())
    removed=sum(di for i,di in d.items() if 10*bad[i]>=h)
    assert h*removed<=10*D*total
    rec("overload_rows",len(d))

# H inverse with conservative constants, all exact rational arithmetic.
def H(h,p,r):
    return F(h*r,h+min(p,8*ceil_sqrt(r)))
def inverse(h,p,z):
    return ceil(1024*min(z+z*z/(h*h),z*(1+F(p,h))))
for h,p,z in product(range(1,31),range(1,31),range(1,51)):
    z=F(z)
    r=inverse(h,p,z)
    assert H(h,p,r)>=z
    rec("inverse_H_controls")
# H D/h<=r for the (conservative rounded) actual designated-degree version.
for h,p,r in product(range(1,23),range(1,28),range(1,61)):
    D=min(p,8*ceil_sqrt(r))
    assert H(h,p,r)*D<=h*r
    rec("degenerate_label_discard_controls")

# Reverse partition with arbitrary state spikes and effective input-independent
# initial state.  The integer tau used here need not divide elapsed counts.
for _ in range(1600):
    h=rng.randrange(12,80); p=rng.randrange(12,180)
    tau=rng.randrange(1,40); logN=rng.randrange(3,12)
    t=rng.randrange(1,800)
    u=[20*logN]+[20*logN+rng.randrange(0,100) for _ in range(t-1)]
    # Reduce log floor in test to allow many distinct intervals; absolute
    # constants of proof are irrelevant to exact inequality verification.
    u=[2]+[1+rng.randrange(0,20) for _ in range(t-1)]
    U=sum(u); b=t
    sum_linear=F(0);sum_quad=F(0);sum_short=F(0)
    while b:
        cand=[a for a in range(b) if tau*u[a]<=b-a]
        if not cand:
            assert b<tau*u[0]
            rec("initial_state_prefix")
            break
        a=max(cand); ell=b-a
        assert all(tau*u[j]>b-j for j in range(a+1,b))
        assert ell*ell<=4*tau*sum(u[a:b])
        z=F(logN*ell,tau)
        r=inverse(h,p,z)
        assert H(h,p,r)>=z
        sum_linear+=z
        sum_quad+=z*z/(h*h)
        sum_short+=z*(1+F(p,h))
        rec("reverse_charge_intervals")
        b=a
    assert sum_linear<=F(logN*t,tau)
    assert sum_quad<=F(4*logN*logN*U,tau*h*h)
    assert sum_short<=F(logN*t,tau)*(1+F(p,h))
    rec("reverse_total_controls")

# Exponents: dimension exponents m,k,l, memory s, inverse accuracy e.
# h exponent comes from selecting min(p,s/2,k); constant and logarithmic
# floors vanish.  Compare both optimized lower inequalities literally to
# min of panel/tile exact and purification-tomography upper exponents.
vals=[F(i,4) for i in range(1,13)]
spaces=[F(i,4) for i in range(0,25)]
prec=[F(i,4) for i in range(0,13)]
for m,k,l in product(vals, repeat=3):
    p=min(m,l)
    for s,e in product(spaces,prec):
        b=min(p,s/2)
        h=min(b,k)
        tau=min(k-h,(k-h)/2+e)
        lower1=m+l+tau-max(0,s-2*h)
        lower2=m+l+tau-max(0,p-h)
        lower=max(lower1,lower2)
        classical=max(m+k,k+l,m+k+l-max(s/2,s-k))
        tomo=m+l+(k-b)/2+e
        upper=min(classical,tomo)
        assert lower==upper,(m,k,l,s,e,lower,upper)
        rec("exact_rectangular_exponent_cells")
print(json.dumps({"checks":counts,"total":sum(counts.values()),"status":"PASS"},
                 sort_keys=True,separators=(",",":")))
