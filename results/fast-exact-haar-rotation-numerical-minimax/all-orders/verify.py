#!/usr/bin/env python3
"""Exact finite controls: standard library only; no floating or tolerance assertions."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import factorial, comb, prod
from collections import Counter
import json

C=Counter()
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def tr(A): return [list(x) for x in zip(*A)]
def add(A,B): return [[a+b for a,b in zip(u,v)] for u,v in zip(A,B)]
def sub(A,B): return [[a-b for a,b in zip(u,v)] for u,v in zip(A,B)]
def mm(A,B):
    Bt=tr(B)
    return [[sum((a*b for a,b in zip(u,v) if a and b),F(0)) for v in Bt] for u in A]
def diag(v): return [[x if i==j else F(0) for j in range(len(v))] for i,x in enumerate(v)]
def rref(A,pivcols=None):
    A=[list(map(F,row)) for row in A]; m=len(A); n=len(A[0])
    if pivcols is None: pivcols=n
    r=0; piv=[]
    for j in range(pivcols):
        z=next((i for i in range(r,m) if A[i][j]),None)
        if z is None: continue
        A[r],A[z]=A[z],A[r]
        v=A[r][j]; A[r]=[a/v for a in A[r]]
        for i in range(m):
            if i!=r and A[i][j]:
                v=A[i][j]; A[i]=[a-v*b for a,b in zip(A[i],A[r])]
        piv.append(j);r+=1
        if r==m: break
    return A,piv
def inv(A):
    n=len(A); R,p=rref([u+w for u,w in zip(A,eye(n))],n)
    assert p==list(range(n)); return [v[n:] for v in R]
def solve(A,y):
    n=len(A[0]); R,p=rref([list(u)+[v] for u,v in zip(A,y)],n)
    assert all(not row[-1] for row in R[len(p):])
    b=[F(0)]*n
    for i,j in enumerate(p): b[j]=R[i][-1]
    assert [sum(a*bj for a,bj in zip(row,b)) for row in A]==list(y)
    return b,len(p)
def powm(A,h):
    B=eye(len(A))
    for _ in range(h): B=mm(B,A)
    return B
def psd(A):
    n=len(A); A=[row[:] for row in A]
    assert A==tr(A)
    for i in range(n):
        p=A[i][i]; assert p>=0
        if p==0:
            assert all(A[i][j]==0 for j in range(i+1,n))
        else:
            for j in range(i+1,n):
                for k in range(j,n):
                    A[k][j]=A[j][k]=A[j][k]-A[i][j]*A[i][k]/p
    return True
def dot(x,y): return sum((a*b for a,b in zip(x,y)),F(0))

def parts(n):
    def rec(a,m):
        if len(a)==n: yield tuple(a); return
        for v in range(m+2): yield from rec(a+[v],max(m,v))
    yield from rec([0],0)
def valid(p,s,typ):
    if typ=="real": return all(v%2==0 for v in Counter(p).values())
    return Counter(p[:s])==Counter(p[s:])
def coarsens(q,p):
    return all(q[i]==q[j] for i in range(len(p)) for j in range(i) if p[i]==p[j])
def assign(p,d):
    return [tuple(a[j] for j in p) for a in permutations(range(d),max(p)+1)]
def reduce_root(hist,d):
    # For the tested small orders the literal phase sums are rational.
    if d==2: return hist[0]-hist[1]
    if d==4:
        assert hist[1]==hist[3]; return hist[0]-hist[2]
    assert d in (3,5) and all(hist[j]==hist[1] for j in range(1,d))
    return hist[0]-hist[1]
def compressed(d,s,typ):
    allp=[p for p in parts(2*s) if valid(p,s,typ)]
    p=[q for q in allp if max(q)<d]
    N=[len(assign(q,d)) for q in p]
    ads=[assign(q,d) for q in p]
    k=len(p); T=[]
    for i,a in enumerate(ads):
        row=[]
        for j,b in enumerate(ads):
            if typ=="real":
                num=sum((-1 if sum((x&y).bit_count() for x,y in zip(u,v))%2 else 1)
                        for u in a for v in b)
            else:
                hist=[0]*d
                for u in a:
                    for v in b:
                        e=(sum(u[l]*v[l] for l in range(s))-
                           sum(u[l]*v[l] for l in range(s,2*s)))%d
                        hist[e]+=1
                num=reduce_root(hist,d)
            assert abs(num)<=N[i]*N[j]
            row.append(F(num,N[i]*d**s))
            C["literal_tensor_entry_products"]+=N[i]*N[j]
            C["compressed_transitions"]+=1
            if max(p[i])+1<s and max(p[j])+1<s:
                assert F(N[i],N[j])*row[-1]**2<=F(1,d*d)
                C["low_low_bounds"]+=1
            elif min(max(p[i])+1,max(p[j])+1)<s:
                assert F(N[i],N[j])*row[-1]**2<=F(1,d)
                C["mixed_bounds"]+=1
        T.append(row)
    pairs=[q for q in allp if max(q)+1==s]
    W=[[F(coarsens(q,b)) for b in pairs] for q in p]
    _,pv=rref(W)
    W=[[row[j] for j in pv] for row in W]
    D=diag(N)
    H=mm(mm(W,inv(mm(mm(tr(W),D),W))),mm(tr(W),D))
    assert mm(H,H)==H and mm(T,H)==H and mm(H,T)==H
    assert mm(tr(H),D)==mm(D,H)
    assert psd(sub(D,mm(mm(tr(T),D),T)))
    E=sub(T,H)
    for L in (2,3):
        assert sub(powm(T,L),H)==powm(E,L)
        C["actual_matrix_power_cells"]+=k*k
    if d>=s:
        for i,q in enumerate(p):
            if max(q)+1==s:
                ov=F(N[i],d**s)
                assert 1-ov<=F(s*(s-1),2*d)
                # Haar projection norm dominates the overlap of the associated
                # unrestricted pair vector with its exact-label pattern.
                assert H[i][i]>=ov
                C["high_pair_projection_guards"]+=1
    C["projection_identity_cells"]+=4*k*k
    return {"field":typ,"d":d,"s":s,"patterns":k,"haar_rank":len(pv)}
examples=[]
for d,s in [(2,1),(2,2),(2,3),(4,1),(4,2),(4,3),(8,1),(8,2)]:
    examples.append(compressed(d,s,"real"))
for d,s in [(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(4,1),(4,2),(4,3),(5,1),(5,2),(5,3)]:
    examples.append(compressed(d,s,"complex"))

# A literal rotation-word law on O(2), independently corrected at all even
# degrees through 2t. Exact trigonometric coordinates are complex-rational pairs.
def cmul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def conj(x): return x[0],-x[1]
def cpow(x,n):
    if n<0:return cpow(conj(x),-n)
    y=(F(1),F(0))
    while n:
        if n&1:y=cmul(y,x)
        n//=2
        if n:x=cmul(x,x)
    return y
def avg(v,w): return sum((a*b for a,b in zip(v,w)),F(0))
def covariance(X,w):
    n=len(X[0]); M=[avg([x[j] for x in X],w) for j in range(n)]
    Z=[[x[j]-M[j] for j in range(n)] for x in X]
    V=[[avg([z[i]*z[j] for z in Z],w) for j in range(n)] for i in range(n)]
    return M,Z,V
def mixture(X,w,target,p):
    M,Z,V=covariance(X,w)
    b,r=solve(V,[(a-c)/p for a,c in zip(M,target)])
    ww=[1-dot(b,z) for z in Z]
    assert all(F(3,4)<=v<=F(5,4) for v in ww)
    assert avg(ww,w)==1
    tot=[q*(1-p+p*v) for q,v in zip(w,ww)]
    assert sum(tot)==1 and all(v>0 for v in tot)
    assert [avg([x[j] for x in X],tot) for j in range(len(M))]==target
    if M!=target and p<1:
        bad=[q*(1-p+p*(1-p*dot(b,z))) for q,z in zip(w,Z)]
        assert [avg([x[j] for x in X],bad) for j in range(len(M))]!=target
        C["wrong_mixture_rejections"]+=1
    C["actual_covariance_cells"]+=len(V)**2
    C["positive_weight_guards"]+=len(w)
    return tot,r
def circle(A,B):
    if A%2 or B%2:return F(0)
    a=A//2;b=B//2
    return F(factorial(2*a)*factorial(2*b),4**(a+b)*factorial(a)*factorial(b)*factorial(a+b))
q=(F(3,5),F(4,5))
rotation=[]
for t,p in [(2,F(1,16)),(3,F(1,37)),(4,F(1,16)),(5,F(1,49)),(6,F(1,32)),(8,F(1,16))]:
    r=t//2
    lamb=[cpow(q,4*j)[0] for j in range(1,2*r+1)]
    L=2
    while max(abs(x**L) for x in lamb)>p/F(64*(r+1)): L+=2
    ks=list(range(-L,L+1,2))
    w=[F(comb(L,(k+L)//2),2**L) for k in ks]
    rot=[cpow(q,k) for k in ks]
    X=[[cpow(z,4*j)[0] for j in range(1,r+1)] for z in rot]
    M,Z,V=covariance(X,w)
    for i in range(1,r+1):
        assert M[i-1]==lamb[i-1]**L
        for j in range(1,r+1):
            a=F(1) if i==j else lamb[abs(i-j)-1]**L
            b=lamb[i+j-1]**L
            assert V[i-1][j-1]==(a+b)/2-M[i-1]*M[j-1]
            C["literal_tensor_square_covariance"]+=1
    W,rank=mixture(X,w,[F(0)]*r,p); assert rank==r
    table={}
    for A in range(2*t+1):
        for B in range(2*t+1-A):
            v=F(0)
            if A%2==0 and B%2==0:
                v=avg([(c**A*s**B+s**A*c**B)/2 for c,s in rot],W)
            assert v==circle(A,B)
            table[A,B]=v
            C["corrected_circle_moments"]+=1
    for a,b,c,e in product(range(2*t+1),repeat=4):
        if a+b+c+e>2*t:continue
        A=a+e;B=b+c
        val=F(0) if (b+e)%2 else (-1)**b*table[A,B]
        ref=F(0) if (b+e)%2 else (-1)**b*circle(A,B)
        assert val==ref; C["actual_O2_polynomial_cells"]+=1
    # actual independent monomial products on a few word matrices. Their
    # distribution equals the sign/swap reduction used in the full table.
    ms=[[[F(ss[i]) if j==pp[i] else F(0) for j in range(2)] for i in range(2)]
        for pp in permutations(range(2)) for ss in product((-1,1),repeat=2)]
    for z in rot[:2]+rot[-2:]:
        c,s=z; R=[[c,-s],[s,c]]
        mats=[mm(mm(a,R),b) for a in ms for b in ms]
        for ex in product(range(3),repeat=4):
            if sum(ex)>4:continue
            val=avg([prod(g[i//2][i%2]**e for i,e in enumerate(ex)) for g in mats],
                    [F(1,len(mats))]*len(mats))
            a,b,c1,e=ex; A=a+e;B=b+c1
            ref=F(0) if (b+e)%2 or A%2 or B%2 else (-1)**b*(z[0]**A*z[1]**B+z[1]**A*z[0]**B)/2
            assert val==ref;C["literal_monomial_sandwich_polynomials"]+=1
    rotation.append({"t":t,"word_length":L,"support":len(w),"covariance_rank":rank})

# Proper complex 2x2 physical fixture: 24 exact unit quaternions, whose
# balanced moments through degree four follow from the independent sphere
# integral. Perturb its positive distribution, and solve a dependent
# covariance system for every real monomial through degree four.
Q=[]
for j in range(4):
    for s in (-1,1): Q.append(tuple(F(s if i==j else 0) for i in range(4)))
for e in product((-1,1),repeat=4): Q.append(tuple(F(a,2) for a in e))
assert len(Q)==24 and all(dot(x,x)==1 for x in Q)
def sphere(ex):
    if any(a%2 for a in ex):return F(0)
    half=[a//2 for a in ex];s=sum(half)
    return F(prod(factorial(2*a)//(2**a*factorial(a)) for a in half),
             prod(4+2*i for i in range(s)))
exs=[e for e in product(range(5),repeat=4) if sum(e)<=4]
X=[[prod(a**j for a,j in zip(x,e)) for e in exs] for x in Q]
target=[sphere(e) for e in exs]
u=[F(1,24)]*24
assert [avg([x[j] for x in X],u) for j in range(len(exs))]==target
eps=F(1,4096); w=[(1-eps)/24]*24;w[0]+=eps
W,rank=mixture(X,w,target,F(1,23))
assert rank< len(exs)
def U(q):
    a,b,c,d=q;return ((a,b),(c,d),(-c,d),(a,-b))
def balanced(U,a,b):
    v=(F(1),F(0))
    for i in a:v=cmul(v,U[i])
    for j in b:v=cmul(v,conj(U[j]))
    return v
for x in Q:
    u0,u1,u2,u3=U(x)
    assert cmul(u0,conj(u0))[0]+cmul(u1,conj(u1))[0]==1
    assert tuple(a+b for a,b in zip(cmul(u0,conj(u2)),cmul(u1,conj(u3))))==(0,0)
    C["physical_SU2_unitarity"]+=1
for d in range(3):
    for a in product(range(4),repeat=d):
        for b in product(range(4),repeat=d):
            vals=[balanced(U(x),a,b) for x in Q]
            assert tuple(avg([v[i] for v in vals],W) for i in (0,1))==tuple(avg([v[i] for v in vals],u) for i in (0,1))
            C["actual_complex_balanced_moments"]+=1
print(json.dumps({"checks":dict(sorted(C.items())),"pattern_cases":examples,
                  "rotation_word_cases":rotation,
                  "complex_dependent_covariance":{"coordinates":len(exs),"rank":rank,"support":len(Q)}},
                 sort_keys=True,indent=2))

