"""Exact fixed-leg ambient tangent slices and small-support partial actions."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from random import Random
from math import lcm,gcd
from flint import fmpq_mat,nmod_mat
import sys,time,json
from reconstruct_DPS48_full_tangent import get_data,froze
from scout_DPS48_partial_stabilizer import gauge_solve,profile
PR=65521

def null(A):
    B,k=fmpq_mat(A).rref();d=len(A[0])
    P=[next(j for j in range(d)if B[i,j])for i in range(k)]
    T=[]
    for j in range(d):
        if j in P:continue
        X=[F(0)]*d;X[j]=F(1)
        for k,r in enumerate(P):X[r]=-F(int(B[k,j].numerator),int(B[k,j].denominator))
        q=lcm(*(x.denominator for x in X));T.append([int(x*q)for x in X])
    return T
def modrank(X,d):
    if not X:return 0
    return nmod_mat(X,PR).rank()
def run():
    name='201';F0,d0=get_data(name);J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());K=[]
    for Q in J['vectors']:
        V=[0]*2304
        for i,v in Q:V[i]=int(v)
        K.append(V)
    T=list(zip(*K,strict=True));piv=[[next(i for i,v in enumerate(C)if v)for C in X]for X in F0]
    Rs=[];G=Random(708840);tt=time.monotonic();fr=froze(F0)
    for lock in range(3):
        A=[]
        for r,i in product(range(48),range(16)):
            Q=F0[lock][r];j=piv[lock][r];u,v=T[(lock*48+r)*16+i],T[(lock*48+r)*16+j]
            R=[x*Q[j]-y*Q[i]for x,y in zip(u,v,strict=True)]
            if any(R):A.append(R)
        N=null(A);d=len(N);L=[]
        for X in N:L.append(tuple(sum(x*z for x,z in zip(X,R,strict=True))for R in T))
        H=list(zip(*L,strict=True));R=[[]for _ in range(48)]
        for a,r,i in product(range(3),range(48),range(16)):
            q=H[(48*a+r)*16+i]
            if any(q):R[r].append(q)
        print('lock',lock,'dimension',d,'basis supports',[(sum(any(any(V[(48*a+r)*16+i]for i in range(16))for a in range(3))for r in range(48)))for V in L],flush=True)
        cand={tuple(int(i==j)for i in range(d))for j in range(d)}
        for j in range(240):
            O=list(range(48));G.shuffle(O)
            if j%3==0:O.sort(key=lambda i:i not in fr)
            if j%3==1:O.sort(key=lambda i:len(R[i]))
            Z=[]
            for r in O:
                if not R[r]:continue
                W=[*Z,*R[r]]
                q=modrank(W,d)
                if q>=d:continue
                Z=W
                if q==d-1:break
            if Z:
                for q in null(Z):cand.add(tuple(q))
        r0=[]
        for x in cand:
            D1=[sum(u*v for u,v in zip(x,V,strict=True))for V in H];S=[r for r in range(48)if any(any(D1[(48*a+r)*16+i]for i in range(16))for a in range(3))]
            r0.append((len(S),len(fr.intersection(S)),x,D1,S))
        r0.sort()
        Q=[]
        for k,(n,f,x,D1,S) in enumerate(r0[:12]):
            X=[[D1[(48*a+r)*16:(48*a+r)*16+16]for r in range(48)]for a in range(3)]
            U=gauge_solve(F0,X,S,lock)
            row=dict(lock=lock,dimension=d,changed=n,changed_frozen=f,coords=[str(sum(u*v for u,v in zip(x,V,strict=True)))for V in zip(*N,strict=True)],terms=S)
            if U is not None:
                A,r=U
                row.update(operators=[profile(Q)for Q in A],matrices=[[[str(Q[i,j])for j in range(16)]for i in range(16)]for Q in A],linear_solve_rank=r)
            print({k:v if k!='matrices'else len(v)for k,v in row.items()},time.monotonic()-tt,flush=True)
            Q.append(row)
        Rs.extend(Q);Path('DPS48-FIXED-LEG-PARTIAL-STABILIZERS.json').write_text(json.dumps(Rs,indent=2)+'\n')
if __name__=='__main__':run()
