#!/usr/bin/env python3
"""Modular ambient Jacobian and coefficient-gradient test along pure conditional orthogonal branches."""
from pathlib import Path
src=Path('verify_D795_Jacobian_and_conditional_gauges.py').read_text().split('X=modes')[0]
exec(src)
from flint import nmod_mat
from random import Random

p=65537
def to(x):
    x=F(x)
    return (x.numerator*pow(x.denominator,-1,p))%p
def mm0(a,b):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*b)] for row in a]
def inv0(a):
    t=(a[0][0]*a[1][1]-a[0][1]*a[1][0])%p
    return [[a[1][1]*pow(t,-1,p)%p,-a[0][1]*pow(t,-1,p)%p],[-a[1][0]*pow(t,-1,p)%p,a[0][0]*pow(t,-1,p)%p]]
def H0(t):
    # Cayley image of H=[[-1,-2],[2,1]], S-skew.
    return mm0([[1-t,-2*t],[2*t,1+t]],inv0([[1+t,2*t],[-2*t,1-t]]))
def kr(a,b):
    return [[a[i//2][j//2]*b[i%2][j%2]%p for j in range(4)] for i in range(4)]
BB0=[tuple(M(t) for t in s) for s in B]
S=[[1,to(F(1,2))],[to(F(1,2)),1]]
G=kr(S,S);Gi=kr(inv0(S),inv0(S))
r=Random(799)
J4=[]
stats=[]
for case in range(2):
    H=[[H0(to(F(r.randint(-11,11),100))) for j in range(3)] for i in range(7)]
    if case==1:
        H=[[[[1,0],[0,1]] for _ in range(3)] for _ in range(7)]
        H[0][1]=H0(to(F(1,13)))
    J4=[]
    for i,tt in enumerate(BB0):
        for qq in BB0:
            s=tuple(kr(tt[j],mm0(mm0(H[i][j],qq[j]),inv0(H[i][(j+1)%3]))) for j in range(3))
            J4.append(s)
    n=48*49
    J=[[0]*n for _ in range(4096)]
    rhs=[0]*n
    for i,atom in enumerate(J4):
        t=[[z for row in a for z in row] for a in atom]
        gg=[[z for row in mm0(mm0(G,a),Gi) for z in row] for a in atom]
        sq=[sum(x*y for x,y in zip(a,b))%p for a,b in zip(t,gg)]
        for j in range(3):
            u,v=(j+1)%3,(j+2)%3
            here=[(iu,iv, a*b%p) for iu,a in enumerate(t[u]) for iv,b in enumerate(t[v]) if a and b]
            for k in range(16):
                col=i*48+j*16+k
                rhs[col]=gg[j][k]*sq[u]*sq[v]%p
                for a,b,val in here:
                    z=[0,0,0];z[j]=k;z[u]=a;z[v]=b
                    J[z[0]*256+z[1]*16+z[2]][col]=val
    rank=nmod_mat(J,p).rank()
    augmented=nmod_mat(J+[rhs],p).rank()
    print(case,rank,augmented,flush=True)
    stats.append(dict(case=case,prime=p,rank=rank,augmented=augmented))
Path('scout-D799-conditional-rotation-stationarity.json').write_text(json.dumps(stats,indent=2)+'\n')
