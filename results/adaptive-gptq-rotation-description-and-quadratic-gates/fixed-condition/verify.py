#!/usr/bin/env python3
"""Finite exact algebraic controls for the adaptive rotation-information theorem."""
from fractions import Fraction as F
import random
import math
import json
from collections import Counter

rng=random.Random(2612261536)
cnt=Counter()

def mat(rows):return tuple(tuple(F(x) for x in r) for r in rows)
def eye(n):return mat([[int(i==j) for j in range(n)] for i in range(n)])
def diag(v):return mat([[v[i] if i==j else 0 for j in range(len(v))] for i in range(len(v))])
def T(A):return tuple(zip(*A))
def mm(A,B):return tuple(tuple(sum((x*y for x,y in zip(r,c)),F(0)) for c in T(B)) for r in A)
def sub(A,B):return tuple(tuple(x-y for x,y in zip(r,s)) for r,s in zip(A,B))
def add(A,B):return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(A,B))
def scale(c,A):return tuple(tuple(c*x for x in r) for r in A)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mv(A,v):return tuple(dot(row,v) for row in A)
def outer(v,w):return tuple(tuple(x*y for y in w) for x in v)
def tr(A):return sum(A[i][i] for i in range(len(A)))
def frob2(A):return sum(x*x for r in A for x in r)
def block(A,rows,cols):return tuple(tuple(A[i][j] for j in cols) for i in rows)
def leading(A,k):return block(A,range(k),range(k))
def invert(A):
    n=len(A)
    if n==0:return F(1),()
    B=[list(r)+list(e) for r,e in zip(A,eye(n))];det=F(1)
    for j in range(n):
        k=next((k for k in range(j,n) if B[k][j]),None)
        assert k is not None
        if k!=j:B[k],B[j]=B[j],B[k];det=-det
        d=B[j][j];det*=d;B[j]=[x/d for x in B[j]]
        for k in range(n):
            if k!=j:
                z=B[k][j];B[k]=[x-z*y for x,y in zip(B[k],B[j])]
    Inv=tuple(tuple(r[n:]) for r in B)
    assert mm(A,Inv)==eye(n)
    return det,Inv
def rank(A):
    B=[list(r) for r in A];n=len(B)
    if not B:return 0
    k=0
    for j in range(len(B[0])):
        i=next((i for i in range(k,n) if B[i][j]),None)
        if i is None:continue
        B[k],B[i]=B[i],B[k];z=B[k][j];B[k]=[x/z for x in B[k]]
        for i in range(k+1,n):
            z=B[i][j];B[i]=[x-z*y for x,y in zip(B[i],B[k])]
        k+=1
        if k==n:break
    return k
def house(v):
    assert dot(v,v)>0
    return sub(eye(len(v)),scale(F(2,1)/dot(v,v),outer(v,v)))
def randorth(n,k=4):
    R=eye(n)
    for _ in range(k):
        v=tuple(F(rng.randint(-3,3)) for i in range(n))
        if not any(v):continue
        R=mm(R,house(v))
    assert mm(R,T(R))==eye(n)
    return R
def pivots(A):
    n=len(A)
    lead=[invert(leading(A,k)) for k in range(n+1)]
    gs=[];pi=[]
    for j in range(n):
        if j==0:v=(F(1),)+tuple(F(0) for _ in range(n-1))
        else:
            c=tuple(A[i][j] for i in range(j))
            v=tuple(-x for x in mv(lead[j][1],c))+(F(1),)+tuple(F(0) for _ in range(n-j-1))
        p=dot(v,mv(A,v))
        assert p==lead[j+1][0]/lead[j][0]
        assert all(mv(A,v)[i]==0 for i in range(j))
        gs.append(v);pi.append(p)
        cnt['actual_cholesky_pivots']+=1
    G=T(tuple(gs))
    assert mm(mm(T(G),A),G)==diag(pi)
    cnt['literal_GtAG_cells']+=n*n
    return pi,G,lead

# Collective derivative compared with a different determinant-ratio derivative.
for n in range(2,10):
    for case in range(5):
        a=F(1,8)
        lams=tuple(F(rng.randint(1,8),8) for _ in range(n))
        R=randorth(n);A=mm(mm(T(R),diag(lams)),R)
        pi,G,lead=pivots(A)
        assert all(a<=p<=1 for p in pi)
        GG=mm(G,T(G))
        assert frob2(GG)<=F(n,1)/(a*a)
        cnt['collective_gradient_norm']+=1
        for trial in range(4):
            E0=mat([[rng.randint(-3,3) for j in range(n)] for i in range(n)])
            E=add(E0,T(E0))
            deref=[]
            for j in range(n):
                t1=tr(mm(lead[j+1][1],leading(E,j+1)))
                t0=tr(mm(lead[j][1],leading(E,j))) if j else 0
                determinant_derivative=pi[j]*(t1-t0)
                v=tuple(G[i][j] for i in range(n))
                assert determinant_derivative==dot(v,mv(E,v))
                deref.append(determinant_derivative);cnt['exact_pivot_differential_checks']+=1
            assert sum(deref)==tr(mm(GG,E))
            cnt['exact_collective_differential_checks']+=1
        R2=randorth(n);B=mm(mm(T(R2),diag(tuple(F(rng.randint(1,8),8) for i in range(n)))),R2)
        pb,_,_=pivots(B)
        assert (sum(pi)/n-sum(pb)/n)**2 <= frob2(sub(A,B))/(a*a*n)
        cnt['literal_mean_pivot_lipschitz_checks']+=1

# Actual conditional Schur and the two retained eigenvalue multiplicities.
for n in range(8,19):
    a=F(1,4);r=n//2
    for trial in range(3):
        R=randorth(n,3)
        A=mm(mm(T(R),diag([a]*r+[F(1)]*(n-r))),R)
        Ai=invert(A)[1]
        previous_det=invert(A)[0]
        for j in range(0,n//4+1):
            C=range(j,n);P=range(j)
            if j:
                S=sub(block(A,C,C),mm(mm(block(A,C,P),invert(block(A,P,P))[1]),block(A,P,C)))
            else:S=A
            d,Si=invert(S)
            assert Si==block(Ai,C,C)
            m=n-j
            assert m-rank(sub(S,scale(a,eye(m))))>=r-j
            assert m-rank(sub(S,eye(m)))>=n-r-j
            cnt['literal_compressed_inverse_cells']+=m*m
            cnt['retained_extreme_multiplicities']+=2
            # Next pivot/Schur determinant recurrence on the same exact matrix.
            if m>1:
                tail=range(1,m);c=block(S,tail,[0])
                Sn=sub(block(S,tail,tail),scale(1/S[0][0],mm(c,T(c))))
                assert d==S[0][0]*invert(Sn)[0]
                cnt['sequential_schur_product_checks']+=1

# Affine extreme-block decomposition: squared coordinate masses are rational
# after choosing rational unit vectors via sphere parametrization.
def sphere(z):
    d=1+dot(z,z)
    return tuple(F(2)*x/d for x in z)+((F(1)-dot(z,z))/d,)
for n in range(4,17):
    a=F(1,4)
    for _ in range(12):
        lams=[a]*(n//3)+[F(1)]*(n//3)+[F(5,8)]*(n-2*(n//3))
        v=sphere(tuple(F(rng.randint(-3,3),5) for i in range(n-1)))
        assert dot(v,v)==1
        L=sum(v[i]**2 for i,x in enumerate(lams) if x==a)
        H=sum(v[i]**2 for i,x in enumerate(lams) if x==1)
        s=L+H
        if not s:continue
        rest=sum(lams[i]*v[i]**2 for i,x in enumerate(lams) if x not in (a,1))
        assert sum(x*t*t for x,t in zip(lams,v))==a*s+(1-a)*s*(H/s)+rest
        cnt['exact_beta_affine_slopes']+=1

# GM tilt: use spectra formed from reciprocal rational-square pairs, gamma
# exactly 1/4 and lambda^(-1/2) exactly rational. Also allow arbitrary
# reciprocal-product factors with convex-interpolated weights 1 and 1/lambda.
for m in range(2,23):
    for case in range(12):
        gamma=F(1,4);a=F(1,32)
        ratios=[F(rng.randint(5,10),5) for _ in range(m//2)]
        lams=[];w=[]
        for r in ratios:
            if case%2:
                lams.extend([gamma*r, gamma/r])
            else:
                lams.extend([gamma*r*r,gamma/(r*r)])
                w.extend([2/r,2*r])
        if m%2:
            lams.append(gamma)
            if not case%2:w.append(F(2))
        assert math.prod(lams)==gamma**m and all(a<=x<=1 for x in lams)
        if case%2:
            # A different valid bounded tilt, with exact rational interpolation.
            s0=sum(lams)-m*gamma
            s1=m-gamma*sum(1/x for x in lams)
            if s0==0:
                w=[F(1)]*m
            else:
                u=s0/(s0-s1);assert 0<=u<=1
                w=[1-u+u/x for x in lams]
        assert all(1<=x<=1/a for x in w)
        alpha=[wi*(li-gamma) for li,wi in zip(lams,w)]
        assert sum(alpha)==0 and sum(li*wi for li,wi in zip(lams,w))==gamma*sum(w)
        cnt['exact_geometric_mean_tilts']+=1
        if not any(alpha):continue
        A=sum(x for x in alpha if x>0)
        p=max(range(m),key=lambda j:alpha[j]);q=min(range(m),key=lambda j:alpha[j])
        b=alpha[p];c=-alpha[q]
        assert A/m<=b<=A and A/m<=c<=A and b<=1/a and c<=1/a
        for trial in range(8):
            t=[F(rng.randint(2,8),4) for _ in range(m)]
            E=sum(alpha[i]*t[i] for i in range(m) if i not in (p,q))
            assert abs(E)<=2*A
            eta=F(1,2**rng.randint(2,96))
            width=min(F(1),eta*a*a*m/2)
            if E>=0:
                t[p]=F(rng.randint(4,8),4);root=(E+b*t[p])/c
                assert 0<=root<=4*m
                t[q]=root+width*F(rng.randint(0,8),8)
            else:
                t[q]=F(rng.randint(4,8),4);root=(-E+c*t[q])/b
                assert 0<=root<=4*m
                t[p]=root+width*F(rng.randint(0,8),8)
            assert width>=eta*a*a
            den=sum(wi*ti for wi,ti in zip(w,t))
            num=sum(li*wi*ti for li,wi,ti in zip(lams,w,t))
            assert den>=F(m,2)
            assert abs(num/den/gamma-1)<=eta
            cnt['exact_two_coordinate_rayleigh_cancellation']+=1

# Synthetic exact determinant/root ledger: choose rational bases for all logs.
for n in range(2,20):
    for case in range(4):
        r=F(101,100);g=F(1,4);det=g**n;gp=g;prod=F(1)
        log_gamma_exponent=0;log_pi_exponents=[]
        for m in range(n,1,-1):
            k=rng.randint(-2,2)
            p=gp*r**((m-1)*k)
            next_gp=gp/r**k
            assert gp**m==det and det/p==next_gp**(m-1)
            log_pi_exponents.append(log_gamma_exponent+(m-1)*k)
            log_gamma_exponent-=k
            prod*=p;det/=p;gp=next_gp
            cnt['exact_gm_target_determinant_updates']+=1
        prod*=gp;log_pi_exponents.append(log_gamma_exponent)
        assert prod==g**n and sum(log_pi_exponents)==0
        cnt['zero_sum_log_pivot_exponent_ledgers']+=1

# Gate net: literal rational sphere-parametrized supports. The Frobenius
# telescoping identity is tested through exact squared Cauchy bounds.
for n in range(2,13):
    for case in range(6):
        R=S=eye(n);d2=F(0);count=0
        for _ in range(12):
            k=rng.randint(2,n);inds=sorted(rng.sample(range(n),k))
            za=tuple(F(rng.randint(-5,5),7) for _ in range(k-1))
            zb=tuple(x+F(rng.randint(-1,1),101) for x in za)
            va=sphere(za);vb=sphere(zb)
            assert dot(va,va)==dot(vb,vb)==1
            v=tuple(va[inds.index(i)] if i in inds else F(0) for i in range(n))
            w=tuple(vb[inds.index(i)] if i in inds else F(0) for i in range(n))
            G=house(v);H=house(w)
            diff=frob2(sub(G,H))
            assert diff<=16*sum((x-y)**2 for x,y in zip(v,w))
            R=mm(R,G);S=mm(S,H);d2+=diff;count+=1
            assert frob2(sub(R,S))<=count*d2
            cnt['literal_continuous_gate_telescopes']+=1

print(json.dumps(dict(sorted(cnt.items())),sort_keys=True,indent=2))
