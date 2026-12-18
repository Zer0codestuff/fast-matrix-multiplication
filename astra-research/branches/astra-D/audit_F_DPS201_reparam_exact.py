"""Reconstruct the eleven external residual products in the rational parameter."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import Counter
import json,math
from sympy import Rational
from sympy.polys.fields import field
from sympy import QQ
from audit_F_DPS201_rank17_implicit_guess import numseries,mult
from audit_F_DPS201_rank17_formal_curve import retA,T

def div(a,b):
    assert b[0];o=[]
    for i,x in enumerate(a):o.append((x-sum(y*z for y,z in zip(b[1:i+1],reversed(o))))/b[0])
    return o

def homo(X):
    N=len(X);assert X[0]==0 and X[1]==1
    R=[[Q(1)]+[Q(0)]*(N-1),list(X)]
    for k in range(2,N):R.append(mult(R[-1],X))
    I=[[Q(int(i==j)) for j in range(N)] for i in range(N)]
    for i in range(N-1,-1,-1):
        for j in range(i+1,N):
            x=R[i][j]
            if x:
                R[i]=[u-x*v for u,v in zip(R[i],R[j])]
                I[i]=[u-x*v for u,v in zip(I[i],I[j])]
    assert all(R[i][j]==int(i==j) for i in range(N) for j in range(N))
    return I

def bm(s):
    C=[Q(1)];B=[Q(1)];L=0;m=1;b=Q(1)
    for n in range(len(s)):
        d=s[n]+sum(C[i]*s[n-i] for i in range(1,L+1))
        if not d:m+=1;continue
        C0=C.copy()
        while len(C)<len(B)+m:C.append(Q(0))
        c=d/b
        for i in range(len(B)):C[i+m]-=c*B[i]
        if 2*L<=n:L=n+1-L;B=C0;b=d;m=1
        else:m+=1
    P=[sum(C[j]*s[i-j] for j in range(min(i+1,len(C)))) for i in range(len(s))]
    while len(P)>1 and not P[-1]:P.pop()
    while len(C)>1 and not C[-1]:C.pop()
    return P,C,L

def rational_curve():
    F=numseries()
    i,j=(16,1,4),(16,1,5)
    X=div(F[i],F[j]);p0,p1=X[0],X[1];X[0]=Q(0);X=[a/p1 for a in X]
    I=homo(X);N=len(X)
    K,t=field('u',QQ)
    def po(P):return sum((K(Rational(q))*t**j for j,q in enumerate(P) if q),K.zero)
    V=[];degrees=Counter()
    for i in range(len(T)):
        Z=[]
        for k in range(3):
            U=[]
            for j in range(8):
                X=F[i,k,j]
                Z0=[sum(X[l]*I[l][h] for l in range(h+1)) for h in range(N)]
                P,Q0,c=bm(Z0)
                degrees[i in (0,3,5,6,7,13),len(P)-1,len(Q0)-1,c]+=1
                U.append(po(P)/po(Q0))
            Z.append(U)
        V.append(Z)
    print('parameter value/slope',p0,p1,'stats',dict(degrees),flush=True)
    return K,t,V,p0,p1,degrees

def addto(K,F):
    U=[K.zero]*512
    for A,B,C in F:
        for i,j,k in product(range(8),repeat=3):
            if A[i] and B[j] and C[k]:U[64*i+8*j+k]+=A[i]*B[j]*C[k]
    return U

if __name__=='__main__':
    K,t,V,p0,p1,degrees=rational_curve()
    D=[K(int(x)) for x in json.load(open('../astra-F/rank48-public/4x4x4_48_201_residual_8cube.json'))['residual']]
    local=(0,3,5,6,7,13)
    print('skip incomplete local Padé lift',flush=True)
    d=None
    Z=addto(K,[U for i,U in enumerate(V) if i not in local]);print('exterior done',flush=True)
    W=[a-b for a,b in zip(D,Z)]
    obj=dict(parameter_ratio=[[16,1,4],[16,1,5]],param_initial=str(p0),param_slope=str(p1),
        exact_whole_identity=d==0,series_degrees={str(k):v for k,v in degrees.items()},local_inds=local,
        recovered_factors=[[[str(x.as_expr()) for x in f] for f in t] if i not in local else None for i,t in enumerate(V)],
        target_local_tensor=[str(x.as_expr()) for x in W])
    Path('audit_F_DPS201_reparam_exact_result.json').write_text(json.dumps(obj,indent=2)+'\n')
