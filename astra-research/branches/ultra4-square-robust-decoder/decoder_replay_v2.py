#!/usr/bin/env python3
"""Full n=3 dense exact recovery in generic factor-extraction cases over F251."""
from functools import lru_cache
from itertools import product,combinations
from random import Random
import numpy as np
from mod_exact import *

class DetJets:
    """Extract the dominant determinant factor along lines when residual factors are simple."""
    def __init__(self,S,n,r,R,p=P):
        self.S=S.reshape(n*n,n*n,n*n)
        self.n=n;self.m=n*n;self.r=r;self.R=R;self.p=p
        self.V=inverse(vandermonde(range(self.m+1),self.m+1,p),p)
        self.e=None
        for _ in range(500):
            v=self.rand()
            if det(self.slice(v),p):
                self.e=v;break
        assert self.e is not None
        self.SE=self.slice(self.e)
        self.tries=0;self.generic=0
    def rand(self):
        return np.array([self.R.randrange(self.p)for _ in range(self.m)],dtype=np.int64)
    def slice(self,x):
        return (x@self.S.reshape(self.m,-1)%self.p).reshape(self.m,self.m)
    def along(self,Y):
        self.tries+=1;p=self.p
        SY=self.slice(Y)
        if not det(SY,p):return None
        vals=np.array([det((self.SE+i*SY)%p,p) for i in range(self.m+1)])
        f=self.V@vals%p
        assert f[-1]
        h=list(map(int,f));d=h.copy()
        for _ in range(self.n-self.r-1):
            d=deriv(d,p);h=gcd(h,d,p)
        if len(h)!=self.n+1 or not h[0]:return None
        self.generic+=1
        return np.array(h,dtype=np.int64)*pow(h[0],-1,p)%p
    @lru_cache(maxsize=None)
    def jets(self,Y):
        p=self.p;Y=np.asarray(Y,dtype=np.int64)
        h=self.along(Y)
        if h is None:
            for _ in range(50):
                W=self.rand();xs=[];vs=[]
                for s in range(1,30):
                    a=self.along((Y+s*W)%p)
                    if a is not None:xs.append(s);vs.append(a)
                    if len(xs)==4:break
                if len(xs)==4:
                    h=(inverse(vandermonde(xs,4,p),p)@np.array(vs)%p)[0];break
        assert h is not None
        _,a,b,c=map(int,h[:4])
        # These are L1, trace(L^2), and one third of trace(L^3).
        return a,(a*a-2*b)%p,(c-a*b+a*a*a*pow(3,-1,p))%p

def jordan_chart(S,n,r,R,p=P,oracle=None):
    D=DetJets(S,n,r,R,p) if oracle is None else oracle
    d=n*n;basis=np.eye(d,dtype=np.int64)
    def V(x):return D.jets(tuple(map(int,x%p)))
    J=[V(e)for e in basis]
    H=np.zeros((d,d),dtype=np.int64)
    U=np.zeros((d,d,d),dtype=np.int64)
    for i in range(d):
        for j in range(i,d):
            H[i,j]=H[j,i]=(V(basis[i]+basis[j])[1]-J[i][1]-J[j][1])*pow(2,-1,p)%p
            for k in range(j,d):
                z=(V(basis[i]+basis[j]+basis[k])[2]-V(basis[i]+basis[j])[2]-
                   V(basis[i]+basis[k])[2]-V(basis[j]+basis[k])[2]+J[i][2]+J[j][2]+J[k][2])%p
                for a,b,c in __import__('itertools').permutations((i,j,k)):
                    U[a,b,c]=z
    M=(U@inverse(H,p).T*pow(2,-1,p))%p
    def mul(x,y):return np.einsum('a,b,abc->c',x,y,M)%p
    def left(x):return np.einsum('a,abc->cb',x,M)%p
    assert np.array_equal(left(D.e),basis)
    for _ in range(80):
        a=D.rand();E=[D.e];poly=None
        for k in range(1,n+1):
            z=mul(E[-1],a)
            sol=solve(np.stack(E,axis=1),z,p)
            if sol is not None:
                poly=list(-sol%p)+[1];break
            E.append(z)
        if poly is None or len(poly)!=n+1:continue
        lam=[x for x in range(p)if peval(poly,x,p)==0]
        if len(lam)!=n:continue
        break
    else: raise AssertionError('no split simple-spectrum element')
    diag=[]
    for u in lam:
        f=D.e.copy()
        for v in lam:
            if u!=v: f=mul(f,(a-v*D.e)%p)*pow((u-v)%p,-1,p)%p
        assert np.array_equal(mul(f,f),f)
        diag.append(f)
    assert np.array_equal(sum(diag)%p,D.e)
    iso={}
    for i,j in combinations(range(n),2):
        N=kernel(np.vstack((left(diag[i])-pow(2,-1,p)*basis,left(diag[j])-pow(2,-1,p)*basis)),p)
        assert N.shape==(d,2)
        u,v=N.T;L=[]
        for z in [u]+[(t*u+v)%p for t in range(p)]:
            if not np.any(mul(z,z)):L.append(z)
        assert len(L)==2 and rank(L,p)==2
        iso[i,j]=L
    units={(i,i):e for i,e in enumerate(diag)}
    units[0,1]=iso[0,1][0]
    for j in range(2,n):
        z=[x for x in iso[1,j]if np.any(mul(units[0,1],x))]
        assert len(z)==1
        units[0,j]=2*mul(units[0,1],z[0])%p
    for j in range(1,n):
        z=[x for x in iso[0,j]if np.any(mul(units[0,j],x))]
        assert len(z)==1
        k=np.flatnonzero(diag[0]+diag[j])[0]
        u=(2*mul(units[0,j],z[0]))%p
        scale=int(u[k])*pow(int(diag[0][k]+diag[j][k])%p,-1,p)%p
        units[j,0]=z[0]*pow(scale,-1,p)%p
    for i,j in product(range(1,n),repeat=2):
        if i!=j:units[i,j]=2*mul(units[i,0],units[0,j])%p
    assert len(units)==d
    chart=np.stack([units[i,j]for i,j in product(range(n),repeat=2)],axis=1)
    assert rank(chart,p)==d
    return chart,(D.tries,D.generic)

def ruling(S,v,n,p=P):
    # S in ordered matrix coordinates. Contract active X against X=uv^T and
    # vary u and the other input, obtaining B coefficients as column vectors.
    d=n*n
    Q=np.array([np.kron(e,v)for e in np.eye(n,dtype=np.int64)],dtype=np.int64)
    R=(Q@S.reshape(d,-1)%p).reshape(n,d,d).transpose(1,0,2).reshape(d,n*d)
    O=kernel(R.T,p).T
    if not len(O):return
    H=np.vstack([O[:,j:d:n] for j in range(n)])
    K=kernel(H,p)
    if K.shape[1]!=1:return
    return K[:,0]

def junction(S,n,p=P):
    E=np.eye(n,dtype=np.int64);W=[ruling(S,e,n,p)for e in E]
    if any(w is None for w in W):return
    U=np.stack(W,axis=1)
    if rank(U,p)!=n:return
    V=inverse(U,p);sig=[1]
    for i in range(1,n):
        q=ruling(S,E[0]+E[i],n,p)
        if q is None:return
        z=V@q%p
        if not z[0]or not z[i]or sum(bool(x)for x in z)!=2:return
        sig.append(int(z[i])*pow(int(z[0]),-1,p)%p)
    return (U*sig%p).T

def recover_in_charts(S,n,r,R,p=P):
    d=n*n
    trans=np.array([j*n+i for i,j in product(range(n),repeat=2)])
    for e in product((False,True),repeat=3):
        F=S
        for a,k in enumerate(e):
            if k:F=np.take(F,trans,axis=a)
        J=[junction(np.transpose(F,(a,(a+1)%3,(a+2)%3)),n,p) for a in range(3)]
        if any(X is None for X in J):continue
        A,B,C=J
        T=np.einsum('ja,bc,di->ijabcd',A,B,C).reshape(d,d,d)%p
        for _ in range(50):
            x=np.array([R.randrange(p)for _ in range(d)],dtype=np.int64)
            Ty=(x@T.reshape(d,-1)%p).reshape(d,d)
            if det(Ty,p):break
        else:continue
        Sy=(x@F.reshape(d,-1)%p).reshape(d,d)
        scales=[q for q in range(1,p) if rank(Sy-q*Ty,p)<=r]
        if len(scales)!=1:continue
        T=T*scales[0]%p
        if any(rank(np.moveaxis(F-T,a,0).reshape(d,-1),p)>r for a in range(3)):continue
        for a,k in enumerate(e):
            if k:T=np.take(T,trans,axis=a)
        return T,e
    raise AssertionError('no verified orientation')

def target(n):
    T=np.zeros((n*n,)*3,dtype=np.int64)
    for i,j,k in product(range(n),repeat=3):T[i*n+j,j*n+k,k*n+i]=1
    return T
def randmat(n,R,p=P):
    while True:
        A=np.array([[R.randrange(p)for _ in range(n)]for _ in range(n)],dtype=np.int64)
        if det(A,p):return A

def fixture(n,r,R,p=P):
    d=n*n
    T=target(n);G=[randmat(d,R,p)for _ in range(3)]
    H=act(T,G,p)
    U=[np.array([[R.randrange(p)for _ in range(r)]for _ in range(d)],dtype=np.int64)for _ in range(3)]
    K=np.array([R.randrange(p)for _ in range(r**3)],dtype=np.int64).reshape((r,)*3)
    E=act(K,U,p)
    assert tuple(rank(np.moveaxis(E,k,0).reshape(d,-1),p)for k in range(3))==(r,)*3
    return (H+E)%p,H,G

def main(seed):
    R=Random(seed);n=3;r=1;p=P
    S,H,G=fixture(n,r,R,p)
    charts=[];trials=[]
    for i in range(3):
        X,record=jordan_chart(np.moveaxis(S,i,0),n,r,R,p)
        charts.append(X);trials.append(record)
    V=act(S,[X.T for X in charts],p)
    W,e=recover_in_charts(V,n,r,R,p)
    full=act(W,[inverse(X.T,p)for X in charts],p)
    assert np.array_equal(full,H)
    print('full scrambled end-to-end',n,'defect margins',(r,)*3,'seed',seed,
          'jets (trials,accepted)',trials,'chosen transposes',e,'checked coefficients',n**6,flush=True)
    for n,r in ((5,2),(6,2),(8,3)):
        S,H,G=fixture(n,r,R,p)
        E=[inverse(X.T,p)for X in G]
        # Independently scramble the supplied determinant charts by physical
        # sandwiches and arbitrary local transposition. Only this test stage
        # receives charts, never the hidden junctions.
        for i in range(3):
            X=np.kron(randmat(n,R,p),randmat(n,R,p))%p
            if R.randrange(2):X=X[:,[j*n+k for k,j in product(range(n),repeat=2)]]
            E[i]=E[i]@X%p
        W,e=recover_in_charts(act(S,[X.T for X in E],p),n,r,R,p)
        Z=act(W,[inverse(X.T,p)for X in E],p)
        assert np.array_equal(Z,H)
        print('scrambled-orientation junction fixture',n,'defect margins',(r,)*3,
              'chosen transposes',e,'checked coefficients',n**6,flush=True)

if __name__=='__main__':
    import sys
    main(int(sys.argv[1])if len(sys.argv)>1 else 726882)
