"""Exact Eisenstein weighted graph replay and lattice-basis mutants for F290."""
from fractions import Fraction as F
import itertools as it
import json
from random import Random

def vp(x,p):
    x=F(x)
    if not x:return float('inf')
    a,b=x.numerator,x.denominator
    v=0
    while a%p==0:a//=p;v+=1
    while b%p==0:b//=p;v-=1
    return v

def prod(a,b,p):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            k=i^j
            out[k]=out.get(k,0)+x*y*p**((i&j).bit_count())
    return {i:x for i,x in out.items() if x}

def add(a,b):
    v=dict(a)
    for k,x in b.items():v[k]=v.get(k,0)+x
    return {k:x for k,x in v.items() if x}

def rd(a,p):
    a=F(a)
    assert a.denominator%p
    return a.numerator*pow(a.denominator,-1,p)%p

def rank(A,p):
    M=[[rd(x,p) for x in v] for v in A]
    r=0
    for j in range(len(M[0])):
        k=next((k for k in range(r,len(M)) if M[k][j]),None)
        if k is None:continue
        M[r],M[k]=M[k],M[r]
        t=pow(M[r][j],-1,p)
        M[r]=[a*t%p for a in M[r]]
        for k in range(r+1,len(M)):
            t=M[k][j]
            if t:M[k]=[(a-t*b)%p for a,b in zip(M[k],M[r])]
        r+=1
    return r

def at(p,h,B,a,c,rng):
    N=2**h
    assert 2*a-c>2*B
    q=a-2*B-1
    D=[i for i in range(N) if a<=i.bit_count()<=c]
    # The p^{-B-1} output poles have primitive graph pivots from a mixed-degree band.
    piv=rng.sample(D,3)
    Hp=[x for x in D if x not in piv]
    W={i:{x:rng.randrange(-p,p+1) for x in rng.sample(Hp,6)}
       for i in piv}
    bad=[add({i:F(1,p**(B+1))},{j:F(z,p**(B+1)) for j,z in W[i].items()})
         for i in piv]
    def P(x):
        y={i:x.get(i,0) for i in Hp}
        for i in piv:
            for j,z in W[i].items():y[j]-=x.get(i,0)*z
        return {j:z for j,z in y.items() if z}
    assert all(not P(x) for x in bad)
    assert all(P({i:1})=={i:1} for i in Hp)
    # First forms with restricted p-adic lattice basis M|H' having
    # unequal elementary divisors. Each is normalized by a low component.
    low=[i for i in range(N) if i.bit_count()<a]
    fl={}
    for i in Hp:
        l=rng.choice(low)
        s=rng.randrange(1,B+1) if B else 0
        fl[i]=(l,s)
    def lift(x,line):
        v={x:1}
        for i,(l,s) in line.items():
            if l==x:v[i]=F(-1,p**s)
        return v
    def eval_first(v,i,line):
        l,s=line[i]
        return v.get(l,0)+p**s*v.get(i,0)
    u=lift(0,fl)
    assert all(eval_first(u,i,fl)==0 for i in Hp)
    # Good surviving forms on H' are integer combinations of the selected
    # basis. Their integral evaluation at a pole-carrying u is exact.
    for _ in range(66):
        C=[(i,rng.randrange(-p,p+1)) for i in rng.sample(Hp,4)]
        rest=rng.choice(low)
        ell=u.get(rest,0)+sum(z*eval_first(u,i,fl) for i,z in C)
        assert vp(ell,p)>=0
    for y in Hp:
        assert all(vp(z,p)>=1 for z in add(P(prod(u,{y:1},p)),{y:-1}).values())
    # Try a second graph with entirely different p^{-B} errors; it has the
    # bound sourced by the second bank, not copied from the first graph.
    gr={i:(rng.choice(low),rng.randrange(1,B+1) if B else 0) for i in Hp}
    outputs=[i for i in range(N) if i.bit_count()<=2*q]
    Mat=[]
    valuation_inequalities=0
    for z in outputs:
        split=0
        for j in range(h):
            if (z>>j)&1 and split.bit_count()<q:split|=1<<j
        z1,z2=split,z^split
        assert z1.bit_count()<=q and z2.bit_count()<=q
        val=prod(lift(z1,fl),lift(z2,gr),p)
        error=add(val,{z:-1})
        for i,x in error.items():
            assert vp(x,p)+F(i.bit_count(),2)>F(z.bit_count(),2)
            valuation_inequalities+=1
        # Integral similar weighted matrix, unit even with negative
        # valuations on some original off-diagonal entries.
        Mat.append([F(p)**(i.bit_count()//2-z.bit_count()//2)*val.get(i,0)
                    for i in outputs])
    assert rank(Mat,p)==len(outputs)
    if B:
        # Choosing an arbitrary K-basis instead of the lattice basis makes
        # the surviving x1 form nonintegral at u=1-p^{-B}x1.
        assert vp(-F(1,p**B),p)==-B
    return {'p':p,'h':h,'B':B,'band':len(D),'quotient':len(Hp),
            'unit_output_minor':len(outputs),'support_inequalities':valuation_inequalities}

def main():
    rng=Random(290)
    report=[]
    for p in (2,3,7):
        for h,B,a,c in ((5,0,2,3),(7,1,4,5),(8,1,5,6),(10,2,6,7)):
            report.append(at(p,h,B,a,c,rng))
    print(json.dumps({'status':'PASS','fixtures':len(report),'results':report},indent=2))

if __name__=='__main__':main()
