#!/usr/bin/env python3
"""Exact generic decoder above the worst-case radius, including blinded size 3."""
from functools import lru_cache
from itertools import product
from random import Random
import numpy as np
from sympy import Poly, symbols, ZZ, QQ
from sympy.polys.matrices import DomainMatrix
from mod_exact import P,rank,act,inverse,vandermonde
from decoder_replay_v2 import target,randmat,jordan_chart
from two_low_replay_v2 import high_fixture,recover

def int_act(T,G):
    for i,X in enumerate(G):
        T=np.moveaxis(np.tensordot(X,T,axes=(1,i)),0,i)
    return T
def shear(d,R,n):
    X=np.eye(d,dtype=np.int64)
    for _ in range(n):
        i,j=R.sample(range(d),2);X[i]=(X[i]+R.choice((-1,1))*X[j])
    X=X[R.sample(range(d),d)]
    return X

def explicit():
    n=3;d=n*n
    T=target(n);E=np.zeros_like(T)
    # Opposite cross updates form a 2-cycle in both pencil modes B and C:
    # in B multiplicity i, in C multiplicity j. Common choices k_B=2,k_C=1
    # keep the cycle's adjugate entries independent of a handy pivot.
    E[0,1*n+2,1*n+1]=1
    E[1*n+1,0*n+2,1*n+0]=-2
    R=Random(1532133)
    G=[shear(d,R,3)for _ in range(3)]
    H=int_act(T,G);F=int_act(T+E,G)
    return F,H,G

def determinant_poly(S):
    d=len(S);x=symbols(f'x0:{d}');K=ZZ.poly_ring(*x)
    Z=[[[int(a)for a in M]for M in X]for X in S]
    F=[[K.from_sympy(sum(Z[k][i][j]*x[k]for k in range(d)))for j in range(d)]for i in range(d)]
    D=DomainMatrix(F,(d,d),K).det()
    return Poly(K.to_sympy(D),*x,domain=QQ)

class FactoredJets:
    def __init__(self,f,n,r,R,p=P):
        self.f=f;self.n=n;self.r=r;self.R=R;self.p=p
        d=n*n;self.coeff=[(m,int(c.numerator)*pow(int(c.denominator),-1,p)%p)for m,c in f.terms()]
        while True:
            x=np.array([R.randrange(p) for _ in range(d)],dtype=np.int64)
            if (v:=self.eval(x)):
                self.e=x;self.z=pow(v,-1,p);break
        self.V=inverse(vandermonde(range(n+1),n+1,p),p)
        self.tries=0;self.generic=0
    def rand(self):
        return np.array([self.R.randrange(self.p)for _ in range(self.n**2)],dtype=np.int64)
    def eval(self,x):
        p=self.p
        vals=[]
        for m,c in self.coeff:
            z=c
            for i,k in enumerate(m):
                if k:z=z*pow(int(x[i]),k,p)%p
            vals.append(z)
        return sum(vals)%p
    @lru_cache(maxsize=None)
    def jets(self,Y):
        p=self.p;Y=np.asarray(Y,dtype=np.int64)
        self.tries+=1;self.generic+=1
        D=np.array([self.eval((self.e+t*Y)%p)for t in range(self.n+1)],dtype=np.int64)
        _,a,b,c=map(int,self.V@D*self.z%p)
        return a,(a*a-2*b)%p,(c-a*b+a*a*a*pow(3,-1,p))%p

def full():
    S,H,G=explicit();p=P;R=Random(1915577);n=3;r=2;charts=[]
    for a in (1,2):
        X=np.moveaxis(S,a,0)
        det=determinant_poly(X)
        _,f=det.factor_list()
        assert sorted((h.total_degree(),e)for h,e in f)==[(3,1),(6,1)]
        factor=next(h for h,e in f if h.total_degree()==3)
        DD=FactoredJets(factor,n,r,R,p)
        M,stats=jordan_chart(X%p,n,r,R,p,oracle=DD)
        charts.append(M)
        print('factor recovered by exact Q factoring',a,'degrees/multiplicities',[(h.total_degree(),e)for h,e in f], 'jets',stats,flush=True)
    U,e,z=recover(S%p,n,r,charts,R,p,generic=True)
    assert np.array_equal(U,H%p)
    print('full blind ABOVE worst radius',n,r,'orientation',e,'max CUR attempts',max(t for t,_ in z),'all',n**6,'coefficients',flush=True)

def known(n,r,seed):
    R=Random(seed);S,H,G,m=high_fixture(n,r,R)
    charts=[inverse(X.T)for X in G[1:]]
    for i in range(2):
        A=np.kron(randmat(n,R),randmat(n,R))%P
        if R.randrange(2):A=A[:,[j*n+k for k,j in product(range(n),repeat=2)]]
        charts[i]=charts[i]@A%P
    U,e,z=recover(S,n,r,charts,R,generic=True)
    assert np.array_equal(U,H)
    print('generic above-radius with hidden junctions',n,'defect margins',m,
          'orientation',e,'max CUR attempts',max(t for t,_ in z),'all',n**6,'coefficients',flush=True)
if __name__=='__main__':
    full()
    for n,r in ((5,4),(8,7),(9,8)):known(n,r,7514040*n+r)
