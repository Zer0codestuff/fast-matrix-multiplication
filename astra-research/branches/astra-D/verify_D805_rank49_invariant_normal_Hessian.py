#!/usr/bin/env python3
"""Exact normalized Brent-tangent Lagrangian Hessian for Phi_2,2 at Strassen^2."""
from pathlib import Path
src=Path('verify_D795_Jacobian_and_conditional_gauges.py').read_text().split('X=modes')[0]
exec(src)
from flint import fmpq, fmpq_mat
from fractions import Fraction
from itertools import product
import json

prior=json.loads(Path('verify-D805-common-rotation-normal-split.json').read_text())
Y0=[fmpq(x) for x in prior['all_common_invariant_base_Y']]
def kr(a,b):
    return [[a[i//2][j//2]*b[i%2][j%2] for j in range(4)] for i in range(4)]
BB0=[tuple(M(t) for t in s) for s in B]
B4=[tuple(kr(a,b) for a,b in zip(u,v)) for u,v in product(BB0,repeat=2)]
ss=[[fmpq(1),fmpq(1,2)],[fmpq(1,2),fmpq(1)]]
si=[[fmpq(4,3),-fmpq(2,3)],[-fmpq(2,3),fmpq(4,3)]]
SS=kr(ss,ss);SI=kr(si,si)
flatten=lambda n:[x for r in n for x in r]
I=[[1,0],[0,1]]
Hs=[[[1,0],[0,0]],[[0,1],[0,0]],[[0,0],[1,0]]]
tang=[]
for j in range(3):
    for H,K in product(Hs,repeat=2):tang.append((j,kr(H,K),-1,-1))
    for k,H in product(range(7),Hs):tang.append((j,kr(H,I),-1,k))
    for k,H in product(range(7),Hs):tang.append((j,kr(I,H),k,-1))
n=len(tang)
assert n==153
VV=fmpq_mat(n,n)
def hi(k):return (k//4//2)*2+(k%4//2)
def lo(k):return (k//4%2)*2+(k%4%2)
tbl=[[[Y0[16*hi(a)+4*hi(b)+hi(c)]*Y0[16*lo(a)+4*lo(b)+lo(c)] for c in range(16)] for b in range(16)] for a in range(16)]
BGram=[[SS[i//4][j//4]*SI[j%4][i%4] for j in range(16)] for i in range(16)]
for idx,T in enumerate(B4):
    a0,a1=divmod(idx,7)
    gs=[flatten(mm(mm(SS,a),SI)) for a in T]
    vs=[flatten(a) for a in T]
    G=[sum(x*y for x,y in zip(g,v)) for g,v in zip(gs,vs)]
    active=[(i,j,M) for i,(j,M,ii,jj) in enumerate(tang) if ii in [-1,a0] and jj in [-1,a1]]
    ii=len(active)
    V=fmpq_mat(48,ii)
    for k,(i,j,X) in enumerate(active):
        R=(j+1)%3
        v=[-e for e in flatten(mm(T[j],X))]
        w=flatten(mm(X,T[R]))
        for p in range(16):
            V[16*j+p,k]=fmpq(v[p])
            V[16*R+p,k]=fmpq(w[p])
    H=fmpq_mat(48,48)
    for j in range(3):
        w=G[(j+1)%3]*G[(j+2)%3]
        for p,q in product(range(16),repeat=2): H[16*j+p,16*j+q]=w*BGram[p][q]
    for j,k in [(0,1),(0,2),(1,2)]:
        z=3-j-k
        t=[0,0,0]
        for p,q in product(range(16),repeat=2):
            t[j],t[k]=p,q
            yy=fmpq(0)
            for s,e in enumerate(vs[z]):
                if e:
                    t[z]=s
                    yy+=e*tbl[t[0]][t[1]][t[2]]
            v=2*gs[j][p]*gs[k][q]*G[z]-yy
            H[16*j+p,16*k+q]=v
            H[16*k+q,16*j+p]=v
    block=V.transpose()*H*V
    for p,q in product(range(ii),repeat=2):
        i=active[p][0];j=active[q][0]
        VV[i,j]+=block[p,q]
assert VV==VV.transpose()
# Decimal eigenvalue scouting is optional; the inertia itself below is exact congruence.
def frac(x):return Fraction(str(x))
def exact_psd(M):
    a=[[frac(M[i,j]) for j in range(n)] for i in range(n)]
    pos=neg=0
    for k in range(n):
        at=next((i for i in range(k,n) if a[i][i]),None)
        if at is None:
            nz=next(((i,j) for i in range(k,n) for j in range(i+1,n) if a[i][j]),None)
            if nz is None:return pos,neg,n-k
            # e_i+e_j creates a diagonal pivot, exact congruence.
            i,j=nz
            for z in range(n):a[i][z]+=a[j][z]
            for z in range(n):a[z][i]+=a[z][j]
            at=i
        a[k],a[at]=a[at],a[k]
        for i in range(n):a[i][k],a[i][at]=a[i][at],a[i][k]
        piv=a[k][k]
        if piv>0:pos+=1
        else:neg+=1
        c=[a[i][k]/piv for i in range(k+1,n)]
        nn=n-k-1
        for i in range(nn):
            if c[i]:
                for j in range(i,nn):
                    if c[j]:
                        x=a[k+1+i][k+1+j]-c[i]*a[k][k+1+j]
                        a[k+1+i][k+1+j]=x
                        a[k+1+j][k+1+i]=x
    return pos,neg,0
inertia=exact_psd(VV)
print('inertia',inertia,flush=True)
rows=[[str(VV[i,j]) for j in range(n)] for i in range(n)]
report=dict(variables=n,normalized_tangent_inertia_in_exact_phi_lagrangian=inertia,
            positive=inertia[0],negative=inertia[1],nullity=inertia[2],
            source='dual from D805; convex physical parts from D794; exact rational congruences',
            tangent_generators='3 physical edges × (9 two-active + 21 inner-only + 21 outer-only)',
            hessian_degree2_coefficients=rows)
Path('verify-D805-invariant-normal-Hessian.json').write_text(json.dumps(report,indent=2)+'\n')
