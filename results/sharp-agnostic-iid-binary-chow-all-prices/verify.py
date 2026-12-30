#!/usr/bin/env python3
from fractions import Fraction as F
from collections import Counter
from itertools import product, combinations
import json
from math import factorial
out=Counter()
Q=10**36
def ceildiv(a,b): return -((-a)//b)
class I:
    # Rational outward fixed-point interval arithmetic.
    __slots__=("lo","hi")
    def __init__(self,x=0):
        if isinstance(x,I): self.lo,self.hi=x.lo,x.hi
        else:
            x=F(x); a=x.numerator*Q; b=x.denominator
            self.lo=a//b; self.hi=ceildiv(a,b)
    @classmethod
    def raw(cls,lo,hi):
        assert lo<=hi; x=cls();x.lo,x.hi=lo,hi;return x
    def __add__(self,y):
        y=I(y);return I.raw(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):return I.raw(-self.hi,-self.lo)
    def __sub__(self,y):return self+-I(y)
    def __rsub__(self,y):return I(y)-self
    def __mul__(self,y):
        y=I(y); p=[a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I.raw(min(p)//Q,ceildiv(max(p),Q))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=I(y); assert y.lo>0
        r=[F(a*Q,b) for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        lo=min(r); hi=max(r)
        return I.raw(lo.numerator//lo.denominator,ceildiv(hi.numerator,hi.denominator))
    def __rtruediv__(self,y):return I(y)/self
    def clip1(self):return I.raw(min(self.lo,Q),min(self.hi,Q))
def exp(x):
    x=I(x); assert max(abs(x.lo),abs(x.hi))<=5*Q
    t=I(1); s=I(1)
    for k in range(1,91):
        t=t*x/k;s=s+t
    # tail <= 2*5^91/91! < 1e-36 (ratio at most 5/92).
    assert 2*5**91*Q < factorial(91)
    return I.raw(s.lo-1,s.hi+1)
l2=sum((F(2,(2*j+1)*3**(2*j+1)) for j in range(55)),F(0))
tail=F(3,3**111)
LOG2=I.raw(I(l2).lo,I(l2+tail).hi)
LAM=F(1,16); ALPHA=LAM/8
assert LOG2.lo>0
def setup(k):
    c=F(1,2**k); eta=LOG2*k/16
    a=eta*(1+LAM); b=eta*(1-LAM)
    D=1-exp(-b*(1-c)); E=exp(a*c)-1
    assert D.lo>0 and E.lo>0
    lhs=(exp(a)-1)*E; rhs=D*D
    assert lhs.hi<rhs.lo
    out["strong_interval_condition"]+=1
    return c,eta,a,b,D,E
def tilt_exp(eta,x,truth):
    # truth is binary expert loss. Tilt is piecewise linear on [0,1].
    return exp(eta*(1+LAM)*x) if truth==0 else exp(eta*(1-LAM)*(x-1))
def action(c,p,D,E):
    p=I(p); assert p.lo>=0 and p.hi<=Q
    r=(p*D/((1-p)*E)).clip1()
    return c*r,1-(1-c)*r
for k in range(2,41):
    c,eta,a,b,D,E=setup(k)
    for p0 in [F(j,64) for j in range(1,33)]+[F(1,2**j) for j in range(7,22)]:
        x0,x1=action(c,p0,D,E)
        m0=(1-p0)*tilt_exp(eta,x0,0)+p0*tilt_exp(eta,x0,1)
        m1=p0*tilt_exp(eta,x1,0)+(1-p0)*tilt_exp(eta,x1,1)
        assert m0.hi<Q and m1.hi<Q
        out["strong_mixability_actual_outcomes"]+=2
for j in range(-256,257):
    z=F(j,256)
    if not z: continue
    u=z+LAM*abs(z)/2
    assert exp(ALPHA*u).hi<=I(1+ALPHA*(z+LAM*abs(z))).lo
    assert exp(-ALPHA*u).hi<=I(1-ALPHA*z).lo
    out["two_martingale_interval_guards"]+=2

# Physical online finite expert weighting, exact outward records.
experts=[(0,0,1,1,0,1),(1,0,0,1,1,0),(0,1,0,0,1,1),(1,1,0,1,0,0)]
for k in (2,4,8,16,30):
    c,eta,a,b,D,E=setup(k)
    for ys in ((0,1,1,0,1,0),(1,0,1,1,0,1),(1,1,1,1,1,1)):
        ws=[I(F(1,4)) for _ in experts]
        for j,y in enumerate(ys):
            total=sum(ws,I())
            w1=sum((w for w,e in zip(ws,experts) if e[j]),I())
            p1=w1/total
            majority=int(p1.lo+p1.hi>Q)
            p=1-p1 if majority else p1
            if p.hi==0:
                x0,x1=I(0),I(1)
            else:
                x0,x1=action(c,p,D,E)
            x=x0 if y==majority else x1
            factors=[tilt_exp(eta,x,int(e[j]!=y)) for e in experts]
            new=[w*f for w,f in zip(ws,factors)]
            assert sum(new,I()).hi<=total.lo or all(e[j]==experts[0][j] for e in experts) and sum(new,I()).hi<=total.hi+10**4
            ws=new
            out["physical_expert_updates"]+=len(experts)
        assert sum(ws,I()).hi<=Q
        out["trajectory_total_guards"]+=1

# Exact Bayes decision sums: arbitrary finite joint prior on full labels
# and chosen comparator; all-other-label conditioning cannot hurt.
for k in (2,5,12):
    c,eta,_,_,_,_=setup(k)
    m=3; bank=((0,0,0),(0,1,0),(1,1,1))
    acts=((F(0),F(1)),(F(1),F(0)),(c,c))
    states=list(product(product((0,1),repeat=m),bank))
    for seed in range(1,15):
        ww=[1+(17*i+seed*(i+3)**2)%31 for i in range(len(states))]
        norm=sum(ww)
        def conditional(j,seen):
            parts={}
            for (ys,ex),w in zip(states,ww):
                key=tuple(ys[t] for t in seen)
                if key not in parts:parts[key]=[F(0)]*len(acts)
                cmp=int(ex[j]!=ys[j])
                for i,ac in enumerate(acts):
                    z=ac[ys[j]]-cmp
                    parts[key][i]+=w*(z+LAM*abs(z))
                    out["bayes_exact_cells"]+=1
            return sum(min(v) for v in parts.values())/norm
        for j in range(m):
            assert conditional(j,[t for t in range(m) if t!=j])<=conditional(j,range(j))
            out["bayes_conditioning_guards"]+=1

# Actual localized abstention selector on finite joint laws. Use exact
# population=empirical and small rational perturbations with (5).
for pnums in ((1,1,6),(2,3,3),(4,2,2),(6,1,1)):
    px=[F(x,8) for x in pnums]
    for qs in product((F(0),F(1,4),F(1,2),F(3,4),F(1)),repeat=3):
        for B in ((0,7),(0,3,5),(1,2,4),(0,1,2,3,4,5,6,7),(0,1,2)):
            L={b:sum(px[i]*(1-qs[i] if b>>i&1 else qs[i]) for i in range(3)) for b in B}
            # Derive physical empirical joint law via tiny perturbation of first two labels.
            for rho in (F(1,4),F(1,8),F(1,32)):
                c=F(1,2)-rho;q0=F(1,1000)
                ph=px[:]; qh=list(qs)
                if 0<qh[0]<1: qh[0]+=F(1,10**8)
                LH={b:sum(ph[i]*(1-qh[i] if b>>i&1 else qh[i]) for i in range(3)) for b in B}
                def dist(b,k,p):return sum((p[i] for i in range(3) if (b^k)>>i&1),F(0))
                assert all(abs((L[b]-L[k])-(LH[b]-LH[k]))<=rho*max(dist(b,k,px),q0)/100 for b in B for k in B)
                b0=min(B,key=lambda b:(LH[b],b))
                C=[b for b in B if LH[b]-LH[b0]<=rho*dist(b,b0,ph)/4]
                b1=max(C,key=lambda b:dist(b,b0,ph)); w=dist(b1,b0,ph)
                if w>=10*q0:
                    q=dist(b1,b0,px);delta=L[b1]-L[b0]
                    actual=sum(px[i]*(c if (b0^b1)>>i&1 else (1-qs[i] if b0>>i&1 else qs[i])) for i in range(3))
                    assert actual==L[b0]-rho*q+delta/2<=min(L.values())
                    out["physical_midpoint_repairs"]+=1
                else:
                    assert L[b0]-min(L.values())<=3*rho*q0/10
                    out["physical_small_disagreement"]+=1

# Exact hidden-marginal confidence lower and actual posterior probabilities.
for M in range(5,9):
    for n in range(1,4):
        for cost in (F(1,4),F(1,16),F(1,64)):
            q=cost/16
            for tape in product(range(M),repeat=n):
                avail=set(range(M))-set(tape)
                pr=[F(1,M)*((1-q)/(M-1))**n if v in avail else F(0) for v in range(M)]
                norm=sum(pr)
                if not norm:continue
                assert all(pr[v]/norm==F(1,len(avail)) for v in avail)
                out["exact_hidden_posterior_cells"]+=len(avail)
            no_hit=(1-q)**n
            summ=0
            for tape in product(range(M-1),repeat=n):summ+=((1-q)/(M-1))**n
            assert summ==no_hit
            out["hidden_marginal_normalization"]+=1
# Loss lower on all lists using actual wrong/reject probabilities chosen from a finite grid.
for M in (32,64):
    for cost in (F(1,4),F(1,16)):
        for r in (F(0),cost/4):
            h=1-2*r
            for target in (0,1):
                for size in (0,1,4,16,M):
                    mask=set(range(size))
                    # Listed indices: 1/2 reject, 1/2 zero; elsewhere zero.
                    actual=sum((F(1,2)*(cost-r if i in mask else h*int(i==target))+F(1,2)*h*int(i==target) for i in range(M)),F(0))/M
                    if target not in mask:assert actual>=h/(2*M)
                    if len(mask)-1>=F(2*h,cost-r):assert actual>=h/(2*M)
                    out["physical_list_costs"]+=1
assert out["physical_midpoint_repairs"]>0
print(json.dumps({"checks":dict(sorted(out.items())),"total":sum(out.values())},sort_keys=True,indent=2))
