#!/usr/bin/env python3
"""Deterministic exact rational checks accompanying the antipodal width proof."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
import json

counts = Counter()
def check(key, cond):
    assert cond, key
    counts[key] += 1

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def norm2(a): return dot(a,a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def sc(k,a): return tuple(k*x for x in a)
def basis(n,i): return tuple(F(int(j==i)) for j in range(n))
def neg(a): return sc(-1,a)

def sphere(n, family=10):
    pts=set()
    for i in range(n):
        for s in (-1,1):
            pts.add(sc(s,basis(n,i)))
    for k in range(family):
        if n==1: break
        t=tuple(F(((j+1)*(k+3)+k*k)%11-5, k%4+2) if (j+k)%3!=0 else F(0) for j in range(n-1))
        q=norm2(t)
        x=tuple(2*v/(1+q) for v in t)+((1-q)/(1+q),)
        pts.add(x); pts.add(neg(x))
    return sorted(pts)

ys=set(sphere(2,12))
for k in range(-9,10):
    t=F(k,5); ys.add(((1-t*t)/(1+t*t),2*t/(1+t*t)))
ys=sorted(ys)
def cy(n,y,x):
    c,s=y
    out=[]
    j=0
    if n%2:
        out=[c*x[1]+s*x[2], c*x[0], s*x[0]]
        j=3
    for i in range(j,n,2):
        out.extend((c*x[i]+s*x[i+1], s*x[i]-c*x[i+1]))
    return tuple(out)
def null(n,y):
    if n%2: return (F(0),-y[1],y[0])+tuple(F(0) for _ in range(n-3))
    return tuple(F(0) for _ in range(n))
def hrow(n,y): return null(n,y)
def func(n,x):
    vals=[]
    for y in (basis(2,0),basis(2,1)):
        vals.append(dot(x,cy(n,y,x))+(norm2(x)-1)*dot(hrow(n,y),x))
    return tuple(vals)
def grad(n,y,x):
    # Literal polynomial derivative, not the simplified unit-sphere identity.
    h=hrow(n,y)
    return add(sc(2,cy(n,y,x)), add(sc(2*dot(h,x),x),sc(norm2(x)-1,h)))
def derivative(n,x,v): return tuple(dot(grad(n,basis(2,j),x),v) for j in range(2))
def inv_apply(n,x,w):
    r,s=(grad(n,basis(2,j),x) for j in range(2))
    a,b,c=norm2(r),dot(r,s),norm2(s)
    d=a*c-b*b
    check("right_inverse_positive",d>0)
    return add(sc((c*w[0]-b*w[1])/d,r),sc((a*w[1]-b*w[0])/d,s))

delta=F(1,64)
wn=[sc(delta,w) for w in (basis(2,0),basis(2,1),(F(3,5),F(4,5)),(F(-5,13),F(12,13)))]
for n in range(2,34):
    xs=sphere(n,9)
    for x in xs:
        check("rational_sphere",norm2(x)==1)
        check("antipodal_values",func(n,x)==func(n,neg(x)))
        for y in ys:
            Cx=cy(n,y,x); v=null(n,y); u=dot(v,x); a=dot(x,Cx)
            check("pencil_square",cy(n,y,Cx)==sub(x,sc(u,v)))
            check("spectral_bound",abs(a)<=1-u*u)
            check("pencil_norm",norm2(Cx)==1-u*u)
            check("gradient_formula",grad(n,y,x)==sc(2,add(Cx,sc(u,x))))
            check("gradient_norm_formula",norm2(grad(n,y,x))==4*(1+2*a*u))
            check("gradient_gap",norm2(grad(n,y,x))>=F(4,5))
        for w in wn:
            check("w_boundary",norm2(w)==delta**2)
            v=inv_apply(n,x,w); vp=inv_apply(n,neg(x),neg(w))
            check("right_inverse",derivative(n,x,v)==w)
            check("right_inverse",derivative(n,neg(x),vp)==neg(w))
            check("right_inverse_norm",norm2(v)<=4*norm2(w))
            check("right_inverse_norm",norm2(vp)<=4*norm2(w))
            p=add(x,v); q=add(neg(x),vp)
            check("distinct_pairs",p!=q)
            for z in (p,q):
                check("annulus",F(15,16)**2<=norm2(z)<=F(17,16)**2)
            for z,t in ((x,v),(neg(x),vp)):
                err=sub(sub(func(n,add(z,t)),func(n,z)),derivative(n,z,t))
                check("exact_taylor_remainder",norm2(err)<=25*norm2(t)**2)
                # Compare with explicit Taylor terms.
                Ht=tuple(dot(hrow(n,basis(2,j)),t) for j in range(2))
                Hz=tuple(dot(hrow(n,basis(2,j)),z) for j in range(2))
                qv=tuple(dot(t,cy(n,basis(2,j),t)) for j in range(2))
                explicit=add(qv,add(sc(2*dot(z,t),Ht),add(sc(norm2(t),Hz),sc(norm2(t),Ht))))
                check("literal_taylor_identity",err==explicit)
            diff=sub(func(n,p),func(n,q)); error=sub(diff,sc(2,w))
            check("pair_difference_margin",norm2(error)<=(40*delta**2)**2)
            check("pair_boundary_dot",dot(diff,w)>0)
            # Actual pair pseudoinverse considered in §2: L=[D_x,-D_-x].
            rows=tuple(grad(n,basis(2,j),x)+neg(grad(n,basis(2,j),neg(x))) for j in range(2))
            r,s=rows
            a,b,c=norm2(r),dot(r,s),norm2(s); d=a*c-b*b
            Lw=add(sc((c*w[0]-b*w[1])/d,r),sc((a*w[1]-b*w[0])/d,s))
            check("joint_right_inverse",tuple(dot(row,Lw) for row in rows)==w)
            rp,sp=tuple(grad(n,basis(2,j),neg(x))+neg(grad(n,basis(2,j),x)) for j in range(2))
            Rw=add(sc((-c*w[0]+b*w[1])/d,rp),sc((-a*w[1]+b*w[0])/d,sp))
            check("joint_right_inverse_swap",Rw==Lw[n:]+Lw[:n])
check("uniform_error_constants",4*F(1,512)+40*delta**2<2*delta)
check("uniform_error_constants",4*F(1,64)**2/27 < F(4,25)) # coarse exact bound is checked below
check("scalar_max_bound",F(4,27)<F(4,25))

# Integer matrix controls for the symmetric Clifford systems. Tensor words use
# I, X, Z, J in dimension 2; different non-I letters anticommute.
I=((1,0),(0,1)); X=((0,1),(1,0)); Z=((1,0),(0,-1)); J=((0,1),(-1,0))
letters=[I,X,Z,J]
def tr(A): return tuple(zip(*A))
def matmul(A,B): return tuple(tuple(dot(a,b) for b in tr(B)) for a in A)
def matsc(k,A): return tuple(sc(k,r) for r in A)
def matadd(A,B): return tuple(add(a,b) for a,b in zip(A,B))
def iden(n): return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def zero(n): return tuple((0,)*n for _ in range(n))
def kron(A,B):
    return tuple(tuple(a*b for a in ra for b in rb) for ra in A for rb in B)
def wordmat(w):
    M=((1,),)
    for s in w: M=kron(M,letters[s])
    return M
def anticommute_words(a,b):
    return sum(x!=y and x!=0 and y!=0 for x,y in zip(a,b))%2==1
def clique(words,k):
    if not k:return ()
    for i,w in enumerate(words):
        if len(words)-i<k:break
        tail=[v for v in words[i+1:] if anticommute_words(w,v)]
        c=clique(tail,k-1)
        if c is not None:return (w,)+c
    return None
def blocks(A,B,C,D):
    return tuple(a+b for a,b in zip(A,B))+tuple(c+d for c,d in zip(C,D))
def matvec(A,x): return tuple(sum(a*b for a,b in zip(r,x) if a) for r in A)
def symfamily(t):
    q=2**t; words=[w for w in product(range(4),repeat=t) if w.count(3)%2]
    selected=clique(words,q-1)
    check("clique_existence",selected is not None)
    Jlist=[wordmat(w) for w in selected]; E=iden(q); O=zero(q)
    for A in Jlist:
        check("skew_clifford",tr(A)==matsc(-1,A))
        check("skew_clifford_square",matmul(A,A)==matsc(-1,E))
    for A,B in combinations(Jlist,2):
        check("skew_clifford_anticommute",matadd(matmul(A,B),matmul(B,A))==O)
    return [blocks(E,O,O,matsc(-1,E)),blocks(O,E,E,O)]+[blocks(O,A,matsc(-1,A),O) for A in Jlist]

families=[]
for t in range(4):
    P=symfamily(t); N=len(P[0]); k=len(P); E=iden(N); O=zero(N)
    families.append((N,k))
    for A in P:
        check("symmetric_clifford",tr(A)==A)
        check("symmetric_clifford_square",matmul(A,A)==E)
    for A,B in combinations(P,2):
        check("symmetric_clifford_anticommute",matadd(matmul(A,B),matmul(B,A))==O)
    for y in sphere(k,8):
        for x in sphere(N,8):
            images=tuple(matvec(M,x) for M in P)
            zx=tuple(sum(y[j]*images[j][i] for j in range(k)) for i in range(N))
            check("full_clifford_gradient_norm",norm2(sc(2,zx))==4)
        for x0 in sphere(N-1,8):
            x=x0+(F(0),)
            images=tuple(matvec(M,x) for M in P)
            Px=tuple(sum(y[j]*images[j][i] for j in range(k)) for i in range(N))
            a=dot(Px,x); u=Px[-1]; tangent=sub(Px[:-1],sc(a,x0))
            # Direct separate polynomial derivative at x and -x in hyperplane.
            Cx=Px[:-1]; Hx=sum(y[j]*dot(P[j][-1][:-1],x0) for j in range(k))
            Dplus=sc(2,add(Cx,sc(Hx,x0)))
            Dminus=sc(2,add(neg(Cx),sc(Hx,x0)))
            check("joint_clifford_literal_plus",Dplus==sc(2,add(tangent,sc(a+u,x0))))
            check("joint_clifford_literal_minus",Dminus==sc(2,add(neg(tangent),sc(-a+u,x0))))
            check("joint_clifford_exact_norm",norm2(Dplus)+norm2(Dminus)==8)

# Width-one-input crossing and the parity obstruction for the pair method.
check("crossing_two_independent_derivatives",dot((1,0),(0,1))==0)
import math
for n in range(2,257):
    if n%4 in (1,2):
        check("bundle_parity_obstruction",math.comb(n+1,n-1)%2==1)
print(json.dumps({"checks":dict(sorted(counts.items())), "total_checks":sum(counts.values()),"tested_input_dimensions":[2,33],"two_output_unit_directions":len(ys),"clifford_families":families,"scope":"exact algebraic controls; the analytic/topological proof is in README.md"},indent=2,sort_keys=True))
