#!/usr/bin/env python3
"""Small exact field controls for the C1146 ordinary-pencil proof."""
import json
import random
from pathlib import Path


def add(x,y,p): return tuple((a+b)%p for a,b in zip(x,y))
def sc(k,x,p): return tuple(k*a%p for a in x)
def dot(x,y,p): return sum(a*b for a,b in zip(x,y))%p
def cbar(q,p): return q[0],-q[1]%p
def cprod(x,y,p):
    return ((x[0]*y[0]-x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
def qbar(q,p): return (q[0],)+tuple(-a%p for a in q[1:])
def qprod(x,y,p):
    a,b,c,d=x
    e,f,g,h=y
    return tuple(z%p for z in (a*e-b*f-c*g-d*h,
        a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e))
def mul2(x,y,p,extra):
    a,u,v,z=(x[j:j+2] for j in (0,2,4,6))
    b,s,t,w=(y[j:j+2] for j in (0,2,4,6))
    bb=cbar(b,p)
    top=add(cprod(a,w,p),cprod(bb,z,p),p)
    top=add(top,cbar(add(cprod(u,t,p),sc(-1,cprod(v,s,p),p),p),p),p)
    if extra: top=add(top,cprod(cbar(a,p),b,p),p)
    return cprod(a,b,p)+add(cprod(a,s,p),cprod(bb,u,p),p)+add(cprod(a,t,p),cprod(bb,v,p),p)+top
def mul4(x,y,p,extra):
    a,z=x[:4],x[4:]
    b,w=y[:4],y[4:]
    return qprod(a,b,p)+add(qprod(w,a,p),qprod(z,qbar(b,p),p),p)
def rank(rows,p):
    A=[list(v) for v in rows]
    r=0
    for j in range(len(A[0])):
        pi=next((k for k in range(r,len(A)) if A[k][j]%p),None)
        if pi is None: continue
        A[pi],A[r]=A[r],A[pi]
        lead=pow(A[r][j]%p,-1,p)
        A[r]=[a*lead%p for a in A[r]]
        for k in range(len(A)):
            if k==r: continue
            q=A[k][j]%p
            A[k]=[(a-q*b)%p for a,b in zip(A[k],A[r])]
        r+=1
        if r==len(A): break
    return r
def main():
    report=[]
    for p in (13,17,29,101,1009):
        rr=next(j for j in range(1,p) if j*j%p==p-1)
        rng=random.Random(114600+p)
        def rand(d): return tuple(rng.randrange(p) for _ in range(d))
        counts={}
        for q,extra in ((2,False),(2,True),(4,False)):
            fn=mul2 if q==2 else mul4
            zrank=5 if extra else 4
            for _ in range(192):
                if q==2:
                    a,b=(1,0),(0,1)
                else:
                    a=rand(4)
                    while dot(a,a,p)==0: a=rand(4)
                    b=qprod(a,(0,1,0,0),p)
                x,y=a+rand(8-q),b+rand(8-q)
                e=[tuple(int(k==j) for k in range(8)) for j in range(8)]
                X=[fn(x,v,p,extra) for v in e]
                Y=[fn(y,v,p,extra) for v in e]
                assert rank(X,p)==8 and rank(Y,p)==8
                for ii in (rr,-rr):
                    R=[add(v,sc(-ii,u,p),p) for u,v in zip(X,Y)]
                    assert rank(R,p)==zrank
            counts[f"head{q}_extra{int(extra)}"]=dict(count=384,eigen_pencil_rank=zrank)
        report.append(dict(prime=p,imaginary_scalar=rr,checks=counts))
    Path("C-FMM-1146-EXACT-PENCIL-CONTROLS.json").write_text(json.dumps(report,indent=2)+"\n")
    print("checked",len(report)*3*384,"nonreal-analogue eigen pencils over five finite fields")
if __name__=="__main__":main()
