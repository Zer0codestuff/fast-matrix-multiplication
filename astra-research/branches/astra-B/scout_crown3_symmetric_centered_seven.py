"""Find rational symmetric seven-point quadrature for the p=3 one-defect chart."""
from fractions import Fraction as F
from itertools import product,combinations
from math import gcd
from sympy import Matrix
from pathlib import Path
import json,time,sys
def search(H,p=3):
    la=p+2;D=(p-1)*(p+3);t,u=F(-1,4),F(1,6)
    if p==6:t,u=F(-1,6),F(0)
    # Choose theta=den(t) alpha(1+t beta), integral monic characteristic.
    a,b=t.denominator,t.numerator
    aa=3*(a*a+D*b*b);bb=aa*aa-36*a*a*b*b*D
    def fqmul(X,Y,m=0):
        Z=[0]*7
        for i,x in enumerate(X):
            for j,y in enumerate(Y):Z[i+j]+=x*y
        for k in (6,5,4):
            Z[k-2]-=2*aa*Z[k];Z[k-4]-=bb*Z[k]
        return tuple(v%m for v in Z[:4])if m else tuple(Z[:4])
    def fmul(X,Y):
        Z=[F(0)]*4
        for i,x in enumerate(X):
            for j,y in enumerate(Y):
                k=i^j;h=i&j
                Z[k]+=x*y*(-3 if h&1 else 1)*(D if h&2 else 1)
        return tuple(Z)
    V=(0,a,0,b);P=[(1,0,0,0)]
    for _ in range(9):P.append(fmul(P[-1],V))
    gg=(1,0,u,0);G=fmul(gg,fmul(gg,gg))
    tau=(0,-2*la,0,-2*(la*(la-1)-2))
    mu=[sum(x*y for x,y in zip(tau,fmul(G,X),strict=True))for X in P]
    U=Matrix([[mu[i+j]for j in range(4)]for i in range(3)]);C=U.nullspace();assert len(C)==1
    w=[F(v)for v in C[0]]
    P0=65521
    def uval(x):return x.numerator*pow(x.denominator,-1,P0)%P0
    def norm(A):
        t=pow(next(v for v in A if v),-1,P0);return tuple(t*x%P0 for x in A)
    target=norm(list(map(uval,w)))
    S=sorted(set(F(a,b)for b in (1,2,3,4)for a in range(-H,H+1)if gcd(a,b)==1))
    S=[s for s in S if (uval(s)**4+2*aa*uval(s)**2+bb)%P0]
    def mv(A,B):return fqmul(A,B,P0)
    def step(A,r):
        a,b,c,d=A
        return (((-r*a-d*bb)%P0),((a-r*b)%P0),((b-r*c-2*aa*d)%P0),((c-r*d)%P0))
    def inv(r):
        Z=(r**3+2*aa*r,r*r+2*aa,r,1)
        return tuple(x%P0 for x in Z) # inverse up to projective scalar
    V=list(map(uval,S));Z=list(map(inv,V));M=len(V);lookup={};t0=time.monotonic();tests=hits=0
    for i in range(M):
        for j in range(i+1,M):
            B=mv(Z[i],Z[j])
            for k in range(j+1,M):lookup.setdefault(norm(mv(target,mv(B,Z[k]))),[]).append((i,j,k))
    out=[]
    for i in range(M):
        A=(-V[i],1,0,0)
        for j in range(i+1,M):
            B=step(A,V[j])
            for k in range(j+1,M):
                C=step(B,V[k])
                for l in range(k+1,M):
                    tests+=1
                    for W in lookup.get(norm(step(C,V[l])),()):
                        X=(i,j,k,l)
                        if not set(X).isdisjoint(W):continue
                        hits+=1;rr=[S[t]for t in sorted((*X,*W))];v=(1,0,0,0)
                        for s in rr:v=fqmul(v,(-s,1,0,0))
                        if any(sum(mu[j+k]*x for j,x in enumerate(v))for k in range(3)):continue
                        q=tuple(map(str,rr))
                        if q not in out:out.append(q);print('FOUND',p,q,flush=True)
    J=dict(p=p,points=len(S),integer_range=H,quartic_coefficients=[bb,0,2*aa,0,1],theta_scale=a,projective_target=list(map(str,w)),tested_quads=tests,target_modular_hits=hits,exact_found=out,seconds=time.monotonic()-t0,scope='same cyclic unit in all phases, rational quadrature nodes from a finite grid; exact orthogonality whenever modular candidate hits')
    Path(f'B-E35-CROWN3-SYMMETRIC-CENTERED-SEVEN-p{p}-H{H}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k!='exact_found'else len(v)for k,v in J.items()},flush=True)
if __name__=='__main__':search(*map(int,sys.argv[1:]))
