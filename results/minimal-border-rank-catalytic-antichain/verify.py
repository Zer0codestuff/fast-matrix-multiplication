#!/usr/bin/env python3
"""Exact coefficient and finite projective controls for the pinned proof."""
from fractions import Fraction
from itertools import permutations, product
from math import gcd
import json

def add(A,B,c=1):
    C=A.copy()
    for i,b in B.items():
        C[i]=C.get(i,0)+c*b
        if not C[i]:del C[i]
    return C
def mul(A,B):
    C={}
    for i,a in A.items():
        for j,b in B.items():C[i+j]=C.get(i+j,0)+a*b
    return {i:c for i,c in C.items() if c}
def mon(c,d):
    return {d:c} if c else {}

def smooth(points):
    n=len(points);D=n+3
    # Native coordinates (1, x_i, z,w), then split coordinates (e_i, f_0,f_z,f_w).
    enc=[[{0:1} for _ in range(D)]]
    for i,(a,b) in enumerate(points):
        u=[{} for _ in range(D)];u[i]={1:1};u[n+1]=mon(-a,2);u[n+2]=mon(-b,2)
        enc.append(u)
    for dz in (n+1,n+2):
        u=[{} for _ in range(D)];u[dz]={3:1};enc.append(u)
    dec=[]
    for i,(a,b) in enumerate(points):
        u=[{} for _ in range(D)];u[1+i]={-1:1};u[n+1]=mon(a,-2);u[n+2]=mon(b,-2)
        dec.append(u)
    for dz in (n+1,n+2):
        u=[{} for _ in range(D)];u[dz]={-3:1};dec.append(u)
    f0=[{} for _ in range(D)];f0[0]={0:1}
    for u in dec:f0=[add(a,b,-1) for a,b in zip(f0,u)]
    dec.insert(n,f0)
    def decode(q):
        out=[{} for _ in range(D)]
        for a,u in zip(q,dec):out=[add(x,mul(a,y)) for x,y in zip(out,u)]
        return out
    def expected(i,j):
        if i>j:i,j=j,i
        v=[{} for _ in range(D)]
        if i==0:v[j]={0:1}
        elif j<=n:
            a,b=points[i-1];c,d=points[j-1];delta=int(i==j)
            v[i]=mon(delta,1)
            v[n+1]=add(mon(delta*a,0),mon(a*c,1))
            v[n+2]=add(mon(delta*b,0),mon(b*d,1))
        elif i<=n:
            v[j]=mon(-points[i-1][j-n-1],2)
        elif i==j:
            v[j]={3:1}
        return v
    for i in range(D):
        v=decode(enc[i]);assert v==[mon(int(i==j),0) for j in range(D)]
        for j in range(D):
            v=decode([mul(x,y) for x,y in zip(enc[i],enc[j])])
            assert v==expected(i,j)
            assert all(d>=0 for r in v for d in r)
    return D**3

cases=0
for n in range(4,12):
    for k in range(1,17):
        points=tuple((1,i-k) for i in range(n-1))+((0,1),)
        cases+=smooth(points)

def cross(P):
    p,q,r,s=P
    det=lambda v,w:v[0]*w[1]-v[1]*w[0]
    return Fraction(det(p,r)*det(q,s),det(p,s)*det(q,r))
far=[]
for k in range(3,60):
    orbit={cross(p) for p in permutations(((1,0),(0,1),(1,1),(k,1)))}
    assert k in orbit and {x for x in orbit if x>2}=={k}
    far.append(orbit)
assert all(A.isdisjoint(B) for i,A in enumerate(far) for B in far[:i])

def normalize(x,y,p):
    return (x*pow(y,-1,p)%p,1) if y%p else (1,0)
finite=[]
for p in (3,5,7,11,13,17,19,23,29):
    def canonical(v):
        det=lambda x,y:(x[0]*y[1]-x[1]*y[0])%p
        return min((det(a,c)*det(b,d)*pow(det(a,d)*det(b,c)%p,-1,p))%p
                   for a,b,c,d in permutations(v))
    base=lambda k:((1,0),(0,1),(1,1),(k,1))
    dictionary={k:canonical(base(k)) for k in range(2,p)}
    total=0
    matrices=((a,b,c,d) for a,b,c,d in product(range(p),repeat=4) if (a*d-b*c)%p)
    if p>7:
        matrices=(x for z in range(p) for x in ((1,z,0,1),(1,0,z,1),(z,1,1,0),(0,1,1,z)))
    for a,b,c,d in matrices:
        for k in range(2,p):
            P=tuple(normalize((a*x+b*y)%p,(c*x+d*y)%p,p) for x,y in base(k))
            assert canonical(P)==dictionary[k];total+=1
    finite.append([p,len(set(dictionary.values())),total])

scheme=0
for p in (3,5,7,9,25):
    for a,b,c,d in product(range(p),repeat=4):
        if not any(gcd(i,p)==1 for i in (a,b,c,d)):continue
        # The four mixed monomials are the individual tensor coordinates.
        mixed=[2*a*c%p,2*a*d%p,2*b*c%p,2*b*d%p]
        assert (not any(mixed))==((a,b)==(0,0) or (c,d)==(0,0))
        scheme+=1

chains=0
for r in range(1,4):
    for aux in range(0,5):
        for row in permutations(range(r+aux)):
            for a in range(r):
                sink=row[a];trail=set()
                while sink>=r:
                    assert sink not in trail;trail.add(sink);sink=row[sink]
                chains+=1
print(json.dumps(dict(smoothing_integer_coefficients=cases,
                      rational_cross_ratio_orbits=len(far),finite_pgl2_controls=finite,
                      mixed_scheme_local_controls=scheme,matched_component_chains=chains),
                 sort_keys=True))
