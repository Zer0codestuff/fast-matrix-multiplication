#!/usr/bin/env python3
"""Exact finite controls for scalar sign/Hamiltonian identities. Not a proof search."""
from fractions import Fraction as F
from itertools import product
from math import factorial
import json

counts = {}
def tick(k, n=1): counts[k]=counts.get(k,0)+n
def sgn(v): return (v>0)-(v<0)
def run(w, first):
    k=0
    for v in w:
        if sgn(v)==first:
            k+=1
            first=-first
    return k
# Ordered literal values and consecutive differences. Oriented sample
# inequalities imply the unoriented sign-count steps in the proof.
for m in range(1,8):
    for w in product(range(-2,3), repeat=m):
        d=[b-a for a,b in zip(w,w[1:])]
        e=[b-a for a,b in zip((0,)+w,w+(0,))]
        for sig in (-1,1):
            t=run(w,sig)
            assert run(d,-sig)>=max(0,t-1)
            tick("ordinary_oriented_difference")
            if t:
                assert run(e,sig)>=t+1
                tick("clamped_oriented_difference")
# Exact polynomial arithmetic, used only for scalar identity verification.
def trim(a):
    a=list(map(F,a))
    while len(a)>1 and a[-1]==0: a.pop()
    return tuple(a or [F(0)])
def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def sc(a,c): return trim([c*x for x in a])
def mul(a,b):
    z=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): z[i+j]+=x*y
    return trim(z)
def pw(a,k):
    r=(F(1),)
    for _ in range(k): r=mul(r,a)
    return r
def der(a,k=1):
    for _ in range(k): a=trim([i*a[i] for i in range(1,len(a))])
    return a
def integ(a,c=0): return trim([c]+[a[i]/(i+1) for i in range(len(a))])
def ev(a,x):
    r=F(0)
    for v in reversed(a): r=r*x+v
    return r
def integral(a): return ev(integ(a),1)
def ham0(w,u,n,d):
    # p'=d+1, psi(w)=w^d, d odd
    h=sc(pw(w,d+1),F(1,d+1))
    for j in range(1,n): h=add(h,sc(mul(der(w,j),der(u,n-j)),(-1)**j))
    return h
def reflected(a):
    r=(F(0),)
    for c in reversed(a): r=add(mul(r,(1,-1)),(c,))
    return r

for n in range(1,17):
    # u=x^n(1-x)^n/(2n)!, w=u^(n), f=1.
    u=sc(mul(pw((0,1),n),pw((1,-1),n)),F(1,factorial(2*n)))
    w=der(u,n)
    for j in range(n):
        assert ev(der(u,j),0)==0 and ev(der(u,j),1)==0
        tick("clamped_trace",2)
    assert der(w,n)==(F((-1)**n),); tick("literal_constant_force")
    assert reflected(u)==u; tick("literal_reflection")
    for j in range(1,32):
        assert ev(u,F(j,32))>0; tick("positive_clamped_samples")
    h=add(ham0(w,u,n,1),u)
    assert len(h)==1; tick("constant_hamiltonian")
    assert h[0]==ev(w,0)**2/2==ev(w,1)**2/2; tick("endpoint_flux",2)
    e=integral(mul(w,w))
    assert integral(u)==e; tick("weak_energy_identity")
    assert h[0]==(F(n)-F(1,2)+1)*e; tick("integrated_hamiltonian")

# Non-Hilbert powers, actual scalar polynomial jets with u^(n)=w^d.
for n in range(1,7):
    for d in (1,3,5,7):
        for co in product((-1,0,1),repeat=4):
            w=trim(co)
            if w==(F(0),): continue
            u=pw(w,d)
            for j in range(n): u=integ(u,F((-1)**j,j+1))
            assert der(u,n)==pw(w,d); tick("literal_constitutive_law")
            h=ham0(w,u,n,d)
            assert der(h)==sc(mul(der(w,n),der(u)),(-1)**(n-1))
            tick("physical_hamiltonian_derivative")

# Piecewise constant derivative on equal spacing. The literal integral
# formula follows by repeated integration of step intervals.
N=8
def value(v,n,x):
    ans=F(0)
    for i,c in enumerate(v):
        a,b=F(i,N),F(i+1,N)
        ans+=c*(max(F(0),x-a)**n-max(F(0),x-b)**n)/factorial(n)
    return ans
for n,env in [(1,(1,1,1,1,-1,-1,-1,-1)),(2,(1,1,-1,-1,-1,-1,1,1))]:
    assert all(value(env,j,F(1))==0 for j in range(1,n+1))
    tick("envelope_actual_clamps",n)
    for v in product((-1,0,1),repeat=N):
        if any(value(v,j,F(1))!=0 for j in range(1,n+1)): continue
        tick("admissible_literal_controls")
        for i in range(17):
            x=F(i,16)
            assert abs(value(v,n,x))<=value(env,n,x)
            tick("physical_pointwise_envelope")

print(json.dumps({"controls":dict(sorted(counts.items())),"total":sum(counts.values()),"status":"all exact controls passed"},sort_keys=True,indent=2))
