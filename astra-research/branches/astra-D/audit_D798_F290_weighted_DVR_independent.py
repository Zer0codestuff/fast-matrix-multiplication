#!/usr/bin/env python3
"""Independent p=3 replay of the F290 main proof guards; no tape searches."""
from fractions import Fraction as F
from itertools import product, permutations
from collections import defaultdict
from pathlib import Path
import random,json
from flint import fmpq,fmpq_mat
P=3
def vp(x):
    x=F(x)
    if not x:return 10000
    a,b=x.numerator,x.denominator
    e=0
    while a%P==0:a//=P;e+=1
    while b%P==0:b//=P;e-=1
    return e
def dot(x,y):return sum(a*b for a,b in zip(x,y))
# Fixed 3×2 list of integral forms (unit coordinate first) spans row restriction
# 3 Z_3². One arbitrary K-basis overshoots the allowed graph depth.
forms=[(1,9,0),(0,0,3),(1,3,0)]
bad_lift=[F(1),-F(1,9),F(0)]
good_lift=[F(1),-F(1,3),F(0)]
assert dot(forms[0],bad_lift)==dot(forms[1],bad_lift)==0
assert vp(dot(forms[2],bad_lift))==-1
assert dot(forms[2],good_lift)==dot(forms[1],good_lift)==0
assert all(vp(dot(x,good_lift))>=0 for x in forms)
# Saturation with two double-digit negative valuations: both are fractions in the
# K-span of a primitive integral graph. Taking the R-span of scaled raw vectors
# instead would not be a unit pivot.
p0=[F(1),F(0),F(3),F(2)]
p1=[F(0),F(1),F(1),F(-1)]
badC=[[a/P**12 for a in p0],[2*a/P**20+b/P**15 for a,b in zip(p0,p1)]]
def proj(v):return (v[2]-3*v[0]-v[1],v[3]-2*v[0]+v[1])
assert all(proj(x)==(0,0) for x in badC)
assert all(proj(x)==tuple(x[2:]) for x in [(0,0,1,0),(0,0,0,1)])
# Weighted determinant permits negative valuations in individual off-diagonal entries.
W=[0,3,6];d=3
RNG=random.Random(798)
nd=0
for rep in range(160):
    m=[[F(P)**((W[c]-W[r])//d+1)*RNG.choice([1,2,-1,-2,4]) if r!=c else F(1+P*RNG.randint(-4,4)) for c in range(3)] for r in range(3)]
    assert any(vp(m[i][j])<0 for i,j in product(range(3),repeat=2) if i!=j)
    for p in permutations(range(3)):
        if p!=(0,1,2):assert sum(vp(m[i][j]) for i,j in enumerate(p))>0
    md=fmpq_mat([[fmpq(str(x)) for x in row] for row in m]).det()
    assert vp(str(md))==0
    nd+=1
# Replace > by >= and an unimodular diagonal no longer suffices.
assert fmpq_mat([['1','3'],['1/3','1']]).det()==0

# Construct a genuine p=3 Eisenstein order u^2=3u+3, h=5, with a noncommutative M2(Z3)
# auxiliary algebra. Take a=4,c=5,B=1: 2a-c>dB, q=a-dB-1=1.
h=5
words=list(product(range(2),repeat=h))
band=[z for z in words if 4<=sum(z)<=5]
out=[z for z in words if sum(z)<=2]
unit=(0,)*h
# Each aux basis coordinate is a 2×2 matrix unit with pair (i,j).
def add_to(A,k,x):
    if x:A[k]+=x
def multiply(A,B):
    C=defaultdict(F)
    for (i,j,a),x in A.items():
        for (u,v,b),y in B.items():
            if j!=u:continue
            menu=[[(0,P),(1,P)] if k+l==2 else [(k+l,1)] for k,l in zip(a,b)]
            for slices in product(*menu):
                z=tuple(t[0] for t in slices);w=F(1)
                for k,s in slices:w*=s
                add_to(C,(i,v,z),x*y*w)
    return dict(C)
def rho2(A):return min([2*vp(c)+sum(z) for (a,b,z),c in A.items() if c]+[10000])
aux=list(product(range(2),repeat=2))
def mkcorr(seq):
    # Nonzero graph corrections with poles in the band, supported on one or two arbitrary aux coords.
    z=defaultdict(F)
    for s in seq:
        p=band[RNG.randrange(len(band))]
        a,b=aux[RNG.randrange(len(aux))]
        z[a,b,p]+=F(RNG.choice([-2,-1,1,2]),3)
    return dict(z)
def add(A,B):return {k:A.get(k,0)+B.get(k,0) for k in set(A)|set(B)}
cor=mkcorr(range(5))
assert rho2(cor)>=2
# Perturbed unit acts mod p as the identity on the whole band after band projection;
# any integral projection to a sub-band graph complement retains that property.
for i,j,z in product(range(2),range(2),band):
    W0=multiply(cor,{(i,j,z):F(1)})
    assert all(vp(v)>0 for key,v in W0.items() if key[2] in band)

xx=list(product(range(2),range(2),out))
cols=[]
for i,j,w in xx:
    chosen=[k for k,t in enumerate(w) if t]
    a=tuple(int(k in chosen[:1]) for k in range(h)); b=tuple(int(k in chosen[1:]) for k in range(h))
    q1=add({(i,j,a):F(1)},mkcorr(range(3)))
    q2=add({(0,0,b):F(1),(1,1,b):F(1)},mkcorr(range(3)))
    res=multiply(q1,q2)
    assert rho2(add(res,{(i,j,w):F(-1)}))>sum(w)
    cols.append([res.get(u,F(0)) for u in xx])
DD=fmpq_mat([[fmpq(str(v)) for v in row] for row in zip(*cols)]).det()
assert vp(str(DD))==0
for j,col in enumerate(cols):
    for i,c in enumerate(col):
        if i!=j:assert 2*vp(c)>sum(xx[j][2])-sum(xx[i][2])
report=dict(p=3,d=2,auxiliary='M2(Z3)', exponent='u²=3u+3',H_band=(4,5),
    initial_bad_projected_vectors=[[str(v) for v in x] for x in badC],rank_tested_matrix=len(cols),
    final_det_v3=vp(str(DD)),arbitrary_K_basis_counterexample_evaluation=str(dot(forms[2],bad_lift)),
    exact_weighted_determinant_stress=nd)
Path('audit-D798-F290-weighted-DVR-independent.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
