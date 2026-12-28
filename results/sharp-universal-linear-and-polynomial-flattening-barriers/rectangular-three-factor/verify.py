#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product,combinations
import json, random, math
class G:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        self.a=Q(a); self.b=Q(b)
    def __add__(self,z):
        z=g(z); return G(self.a+z.a,self.b+z.b)
    __radd__=__add__
    def __neg__(self): return G(-self.a,-self.b)
    def __sub__(self,z): return self+-g(z)
    def __rsub__(self,z): return g(z)+-self
    def __mul__(self,z):
        z=g(z); return G(self.a*z.a-self.b*z.b,self.a*z.b+self.b*z.a)
    __rmul__=__mul__
    def __truediv__(self,z):
        z=g(z); return self*z.conj()*G(1/z.norm2())
    def conj(self): return G(self.a,-self.b)
    def norm2(self): return self.a*self.a+self.b*self.b
    def __eq__(self,z):
        z=g(z); return self.a==z.a and self.b==z.b
    def __bool__(self):return self.a!=0 or self.b!=0
def g(x): return x if isinstance(x,G) else G(x)
def matmul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def adj(A):return [[x.conj() for x in col] for col in zip(*A)]
def eye(n,s=1):return [[G(s if i==j else 0) for j in range(n)] for i in range(n)]
def gram(A):return matmul(adj(A),A)
def sub(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def fro(A):return sum(x.norm2() for row in A for x in row)
def psd(A):
    A=[row[:] for row in A]; n=len(A)
    assert A==adj(A)
    for k in range(n):
        diag=A[k][k]; assert not diag.b
        if diag.a<0:return False
        if not diag:
            if any(A[i][k] for i in range(k+1,n)):return False
        else:
            for i in range(k+1,n):
                for j in range(k+1,n):
                    A[i][j]=A[i][j]-A[i][k]*A[k][j]/diag
    return True
rng=random.Random(202612281158)
stats={'complex_cross_entries':0,'psd_certificates':0,'partial_gram_purities':0,'wick_pairing_terms':0,'koszul_full_rank_tiles':0,'koszul_matrix_entries':0,'rectangular_aspect_ledgers':0,'critical_aspect_examples':0,'multiorder_moment_cases':0}
def coiso(r,n):
    A=eye(n)
    for _ in range(4):
        i,j=rng.sample(range(n),2)
        u=G(Q(3,5));v=rng.choice([G(Q(4,5)),G(0,Q(4,5)),G(0,-Q(4,5))])
        aa=A[i][:];bb=A[j][:]
        A[i]=[u*x+v*y for x,y in zip(aa,bb)]
        A[j]=[-v.conj()*x+u*y for x,y in zip(aa,bb)]
    return A[:r]
for rep in range(32):
    d=rng.randrange(2,5); p=rng.randrange(2,4); q=rng.randrange(2,4)
    m=rng.randrange(2,5); n=rng.randrange(2,5)
    X=coiso(p,d*m); Y=coiso(q,d*n)
    U=[ [row[z*m:(z+1)*m] for row in X] for z in range(d)]
    V=[ [row[z*n:(z+1)*n] for row in Y] for z in range(d)]
    assert matmul(X,adj(X))==eye(p)
    assert matmul(Y,adj(Y))==eye(q)
    # Lift columns into (P,E,Q) rows.
    Uh=[[ (U[e][i][u] if j==v else G()) for u,v in product(range(m),range(q))] for i,e,j in product(range(p),range(d),range(q))]
    Vh=[[ (V[e][j][v] if i==u else G()) for u,v in product(range(p),range(n))] for i,e,j in product(range(p),range(d),range(q))]
    H=matmul(adj(Uh),Vh)
    literal=[[sum(U[e][i][u].conj()*V[e][j][v] for e in range(d)) for i,v in product(range(p),range(n))]
             for u,j in product(range(m),range(q))]
    assert H==literal
    stats['complex_cross_entries']+=m*q*p*n
    assert psd(sub(eye(p*n),gram(H))); stats['psd_certificates']+=1
    assert psd(sub(eye(m*q,d),gram(Uh)));stats['psd_certificates']+=1
    assert psd(sub(eye(p*n,d),gram(Vh)));stats['psd_certificates']+=1
    UV=[u+v for u,v in zip(Uh,Vh)]
    assert psd(sub(eye(m*q+p*n,d+1),gram(UV)));stats['psd_certificates']+=1

def cutpur(entries,S,k):
    blocks={}
    S=set(S)
    for I,val in entries.items():
        i=tuple(I[t] for t in range(k) if t in S)
        j=tuple(I[t] for t in range(k) if t not in S)
        blocks.setdefault(j,[]).append((i,g(val)))
    C={}
    for block in blocks.values():
        for i,x in block:
            for j,y in block:
                C[i,j]=C.get((i,j),G())+x*y.conj()
    return sum(x.norm2() for x in C.values())
def monomial(r,weight):
    cols=list(range(r));rng.shuffle(cols)
    A=[[G() for j in range(r)]for i in range(r)]
    for i,j in enumerate(cols):A[i][j]=weight*rng.choice([G(1),G(-1),G(0,1),G(0,-1)])
    return A
for k in (3,4,5):
    for rep in range(12):
        dims=[rng.randrange(1,4)for _ in range(k)]
        r=rng.randrange(2,5)
        ids=list(product(*map(range,dims)))
        s=min(5,len(ids)); chosen=rng.sample(ids,s)
        weights=[Q(1)]+[Q(0)]*(s-1)
        for i in range(1,s):
            weights[0],weights[i]=Q(3,5)*weights[0],Q(4,5)*weights[0]
        M={I:monomial(r,G(w))for I,w in zip(chosen,weights)}
        assert sum(w*w for w in weights)==1
        H=[[sum(matmul(X,adj(X))[i][j]for X in M.values())for j in range(r)]for i in range(r)]
        K=[[sum(gram(X)[i][j]for X in M.values())for j in range(r)]for i in range(r)]
        assert H==K==eye(r)
        ent={(i,j)+I:X[i][j]for I,X in M.items()for i,j in product(range(r),repeat=2)if X[i][j]}
        idx=range(k+2)
        cuts={S:cutpur(ent,S,k+2)for l in range(k+3)for S in combinations(idx,l)}
        for S,z in cuts.items():
            C=tuple(i for i in idx if i not in S)
            assert z==cuts[C];stats['partial_gram_purities']+=1
        assert cuts[(0,)]==cuts[(1,)]==r
        Sgroups=[S for l in range(k+1)for S in combinations(range(2,k+2),l)]
        Lambda=sum(cuts[(0,)+S]for S in Sgroups)
        assert 2*Lambda==sum(cuts[(0,)+S]+cuts[(1,)+S]for S in Sgroups)
        for S in Sgroups:
            d=math.prod(dims[i-2]for i in S)
            assert cuts[(0,)+S]+cuts[(1,)+S]<=r*(d+1)
        bound=r*Q(sum(min(math.prod(dims[i-2]for i in S),math.prod(dims[i-2]for i in range(2,k+2)if i not in S))+1 for S in Sgroups),2)
        assert Lambda<=bound
        # Direct Wick pairings for E tr(M M* M M*), denominator omitted.
        W=G()
        for I,K0 in product(chosen,repeat=2):
            for bits in product((0,1),repeat=k):
                J=tuple(I[i]if not bits[i] else K0[i]for i in range(k))
                L=tuple(K0[i]if not bits[i] else I[i]for i in range(k))
                if J not in M or L not in M: continue
                W+=tr(matmul(matmul(matmul(M[I],adj(M[J])),M[K0]),adj(M[L])))
                stats['wick_pairing_terms']+=1
        assert W==G(Lambda)
        if k==3:
            d1,d2,d3=dims
            ys=[Q(cuts[(0,j)]+cuts[(1,j)],r)for j in range(2,5)]
            assert (d2*d3-d1)*ys[0]+(d1*d3-d2)*ys[1]+(d1*d2-d3)*ys[2]<=2*(d1*d2*d3-1)
            assert Lambda<=r*(sum(dims)+5)
        stats['multiorder_moment_cases']+=1

def rankmod(A,p):
    A=[[x%p for x in row]for row in A];k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A))if A[i][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i]
        v=pow(A[k][j],-1,p)
        A[k]=[(v*x)%p for x in A[k]]
        for i in range(k+1,len(A)):
            if not A[i][j]:continue
            v=A[i][j];A[i]=[(x-v*y)%p for x,y in zip(A[i],A[k])]
        k+=1
        if k==len(A):break
    return k
for a,b in product(range(1,5),repeat=2):
    h=a+b-1;p=a-1
    Is=list(combinations(range(h),p));Js=list(combinations(range(h),p+1))
    M=[]
    for J,u in product(Js,range(a)):
        row=[]
        for I,v in product(Is,range(b)):
            if not set(I)<set(J):row.append(0);continue
            z=next(iter(set(J)-set(I)))
            row.append((-1)**J.index(z)*(z+1)**(u+v))
        M.append(row)
    assert len(M)==len(M[0])
    for prime in (101,103):
        assert rankmod(M,prime)==len(M)
        stats['koszul_full_rank_tiles']+=1
        stats['koszul_matrix_entries']+=len(M)**2
    assert Q(len(M),math.comb(h-1,p))==h

def ledger(a,b,c):
    S=a+b+c
    simple=Q(a*b*c*(S+5),(a+1)*(b+1)*(c+1))
    assert simple<=S-2
    if a>=b*c:
        lower=upper=b*c
    else:
        g0=min(b,(a+b+c-1)//c)
        a0,b0=a//g0,b//g0;h=a0+b0-1
        assert a0 and b0 and 1<=h<=c
        lower=g0*h
        upper=min(Q(b*c),simple)
        if c>=2:
            rem=a*a+b*b-c*(a+b)+a+b-2
            assert rem>=0
            sharp=Q(a*b*c,(a+1)*(b+1)*(c+1))*(a+b+4+min(Q(c+1),Q(rem,a*b-c)))
            upper=min(upper,sharp)
            assert sharp<=a+b+Q(2*a,b)+8
    target=min(b*c,a+b)
    assert lower<=upper and lower>=target*Q(c-5,c)
    assert upper<=target*Q(c+6,c)
    stats['rectangular_aspect_ledgers']+=1
for a in range(1,51):
    for b in range(1,a+1):
        for c in range(1,b+1):ledger(a,b,c)
for K in (2,3,5,10,20,50,100,1000,10000):
    N=K*K
    ledger(N*N,N*K,N*K)
    assert N*N+2*N*K-2 < N*N+2*N*K
    stats['critical_aspect_examples']+=1
print(json.dumps(stats,sort_keys=True,indent=2))
