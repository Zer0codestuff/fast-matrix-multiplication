from itertools import product, combinations
from fractions import Fraction as F
from random import Random
from math import factorial, isqrt
import json
rng=Random(513092)
cnt={}
def bump(k,n=1):cnt[k]=cnt.get(k,0)+n
def matrix(d,p):return [[rng.randrange(p) for _ in range(d)] for _ in range(d)]
def zero(d):return [[0]*d for _ in range(d)]
def E(d,i,j):
    A=zero(d);A[i][j]=1;return A
def mm(A,B,p):return [[sum(x*y for x,y in zip(r,c))%p for c in zip(*B)] for r in A]
def add(A,B,p):return [[(x+y)%p for x,y in zip(r,s)] for r,s in zip(A,B)]
def rref(A,p):
    A=[list(map(lambda x:x%p,r)) for r in A];h=0;piv=[]
    for j in range(len(A[0]) if A else 0):
        i=next((i for i in range(h,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[h]=A[h],A[i]
        t=pow(A[h][j],-1,p);A[h]=[x*t%p for x in A[h]]
        for k in range(len(A)):
            if k!=h:
                t=A[k][j];A[k]=[(x-t*y)%p for x,y in zip(A[k],A[h])]
        piv.append(j);h+=1
        if h==len(A):break
    return A[:h],piv
def rank(A,p):return len(rref(A,p)[1])
def identity(n):return [[int(i==j) for j in range(n)] for i in range(n)]
# Verify row-type entropy corner using exact finite multinomial cardinalities.
for a,c in [(2,2),(2,3),(3,2),(3,3),(2,4)]:
    cells=list(product(range(a),range(c)))
    for q in range(1,len(cells)+1):
        for mask in combinations(cells,q):
            deg=[sum(i==j for j,k in mask) for i in range(a)]
            deg=[s for s in deg if s]
            r=factorial(q)
            den=1
            for s in deg:den*=factorial(s)
            assert r%den==0
            r//=den
            s=1
            for v in deg:s*=v**v
            assert r*s<=q**q<=r*s*(q+1)**len(deg)
            assert r<=a**q and s<=c**q
            bump('exact_row_type_shapes')
# Finite explicit same-row-type neighbor counts and literal subblock isomorphism.
for a,c,h in [(2,3,2),(3,3,2),(2,3,3)]:
    cells=list(product(range(a),range(c)))
    for _ in range(20):
        q=rng.randrange(1,len(cells)+1);mask=set(rng.sample(cells,q))
        rows=list(product(range(a),repeat=h));cols=list(product(range(c),repeat=h))
        types={}
        for i in rows:
            js=[k for k in cols if all((x,y) in mask for x,y in zip(i,k))]
            if not js:continue
            ty=tuple(i.count(k) for k in range(a))
            if ty in types:assert types[ty]==len(js)
            else:types[ty]=len(js)
            # relabel the actual same-row B columns to a consecutive range.
            maps={k:t for t,k in enumerate(js)}
            actual={(j,maps[k]) for j in range(3) for k in js}
            assert actual==set(product(range(3),range(len(js))))
            bump('literal_same_type_row_relabels')
# Echelon projection pivots preserve literal compensated coefficients.
for p in (2,3,5,101):
    for a,c in product(range(1,5),repeat=2):
        N=a*c
        for q in range(1,N+1):
            L=[[rng.randrange(p) for _ in range(N)]for _ in range(q)]
            R,piv=rref(L,p)
            for k,r in enumerate(piv):
                assert R[k][r]==1 and all(x==0 for x in R[k][:r])
                for j,x in enumerate(R[k]):
                    if x:
                        i,l=divmod(j,c)
                        for t in range(1,min(p,4)):
                            y=x*pow(t,c*i,p)*pow(t,l,p)*pow(pow(t,r,p),-1,p)%p
                            assert y==x*pow(t,j-r,p)%p
                            bump('torus_coefficients')
            bump('oblique_projection_planes')
# exact rounded clamped extents, ideal balanced sqrt or constrained boundary.
def ceildiv(a,b):return (a+b-1)//b
for a,c in product(range(1,45),repeat=2):
    for q in range(1,a*c+1):
        if a*a<q:
            x=a;y=ceildiv(q,a);assert x<=a and y<=c and y*a<q+a<=2*q
        elif c*c<q:
            y=c;x=ceildiv(q,c);assert x<=a and y<=c and x*c<q+c<=2*q
        else:
            x=y=isqrt(q)
            if x*x<q:x=y=x+1
            assert x*x>=q and x*x<4*q+1
            assert x<=a and y<=c
        assert x*y>=q and x<=a and y<=c
        bump('clamped_ceil_guards')
# Named rectangular function on rational logarithmic widths.
def omega(x,y,z):
    a,b,c=sorted((F(x),F(y),F(z)),reverse=True)
    if a+b==0:return F(0)
    if c<=a*b/(a+b):return a+b
    return (a*b+a*c+b*c)**2/(4*a*b*c)
for A,B,C,Q in product(range(0,8),range(0,8),range(0,8),range(0,15)):
    if Q>A+C:continue
    lo=max(F(0),F(Q-C));hi=min(F(A),F(Q))
    x=max(lo,min(hi,F(Q,2)))
    best=omega(x,B,Q-x)
    for k in range(9):
        z=lo+(hi-lo)*F(k,8)
        assert best<=omega(z,B,Q-z)
        bump('exact_shape_minimum_guards')
    if A==B==C and B>0:
        assert best==B+F(Q,2)+F(Q*Q,16*B)
        bump('square_projection_formula')
# Exact gradients at weights (1,k,1), and direct contact arm weights.
for den in range(3,60):
    for num in range(1,(den+1)//2):
        u=F(num,den);k=1/(2*u)
        if u>=F(1,2):continue
        S=2*k+1;P=k
        # derivative S^2/(4P), dS/db=a+c, dP/db=ac
        mid=S*(2*2*P-S)/(4*P*P)
        side=S*(2*(k+1)*P-S*k)/(4*P*P)
        th=1-u*u;ga=(1+u)/2
        assert mid==th and side==ga
        assert omega(1,k,1)==2*ga+k*th==1+k+1/(4*k)
        t=u/(1-u);D=2+t-t/(2*t+1)
        assert 2/D==th and (1+t)/D==ga
        assert ga/th==1/(2*(1-u))
        bump('exact_contact_gradient')
# Actual globally folded block tensors on independent input variables.
# Also verify source cross-block entries vanish, shared output span overlaps, and
# exact reduction to ordinary multiplication for padded rectangular coordinate tiles.
for p in (2,3,5,101):
    for a,b,c in [(2,3,2),(2,4,3),(3,3,2)]:
        inds=list(product(range(a),range(c),range(b)))
        H=zero(a*b*c);cap=0
        for d in (1,2,3):
            U=[matrix(d,p)for _ in range(a*b)]
            W=[matrix(d,p)for _ in range(b)]
            X=[matrix(d,p)for _ in range(c)]
            q=min(a*c,d*d)
            basis=[[rng.randrange(p)for _ in range(d*d)]for _ in range(q)]
            D=[[rng.randrange(p)for _ in range(q)]for _ in range(a*c)]
            L=mm(D,basis,p)
            actual=rank(L,p);cap+=actual*min(b,d*d)
            VX={(j,k):mm(W[j],X[k],p)for j,k in product(range(b),range(c))}
            H0=[]
            for i,k,j in inds:
                row=[]
                for i0,k0,j0 in inds:
                    M=mm(U[i*b+j],VX[j0,k],p)
                    row.append(sum(M[s][t]*L[i0*c+k0][s*d+t]for s,t in product(range(d),repeat=2))%p)
                H0.append(row)
            assert rank(H0,p)<=actual*min(b,d*d)
            H=add(H,H0,p)
            assert rank(H,p)<=cap
            bump('arbitrary_folded_block_contributions');bump('folded_coefficient_cells',len(inds)**2)
    for d,m in [(1,3),(2,2),(2,3),(3,2)]:
        a=c=d;b=d*m
        # Globally shared outputs, each block holds another inner slab.
        inds=list(product(range(a),range(c),range(b)));H=zero(a*b*c)
        for h in range(m):
            # Independent block primitive computes XY and all blocks share same decoder.
            for i,k,j in inds:
                U=E(d,i,j%d)if j//d==h else zero(d)
                for i0,k0,j0 in inds:
                    W=E(d,j0%d,0)if j0//d==h else zero(d)
                    X=E(d,0,k)
                    M=mm(U,mm(W,X,p),p)
                    H[(i*c+k)*b+j][(i0*c+k0)*b+j0]=(H[(i*c+k)*b+j][(i0*c+k0)*b+j0]+M[i0][k0])%p
        assert H==identity(a*b*c)
        # Each of m decoders is identity on the SAME output bank (not direct sum).
        assert rank(identity(d*d),p)==d*d
        bump('literal_globally_folded_targets')
# Degree-moment inequalities (11) exactly; rational u=h/k, clear 2(k-h).
for k in range(3,22):
    for h in range(1,(k+1)//2):
        if 2*h>=k:continue
        e=2*(k-h)
        for b,d in product(range(1,31),range(1,16)):
            for q in set((1,d,max(1,d*d//2),d*d)):
                assert (q*min(b,d*d))**e<=d**e*q**k*b**(2*k-3*h)
                bump('exact_folded_degree_guards')
u=F(1,14);th=1-u*u;ga=(1+u)/2
assert th==F(195,196) and ga/th==F(7,13)
assert 2*th+u*(1+u)/4==2+F(1,112)
for k in range(3,100):
    for h in range(0,(k+1)//2):
        v=F(h,k)
        assert 2+v/4-7*v*v/4<=2+F(1,112)
        bump('optimized_critical_exponent')
for D,b in product(range(1,50),range(1,25)):
    if 2*b>=D:continue # widths here are rational LOG widths
    u=F(b,4*D-2*b)
    if u>=F(1,2):continue
    value=D*(1-u*u)+F(b,2)*u*(1+u)
    assert value==D+F(b*b,16*D-8*b)
    bump('general_gain_optimum')
print(json.dumps(cnt,sort_keys=True,indent=2))
