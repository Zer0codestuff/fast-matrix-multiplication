#!/usr/bin/env python3
"""Independent p=2,5 deformation/clearance audit over integer modules.
All bank-data circuits below actually use integer scalars only."""
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm
from random import Random
from pathlib import Path
import json

class Algebra:
    def __init__(self,p,g):
        self.p=p;self.g=tuple(g);self.d=len(g)
        self.n=(p-1)*self.d
        self.zero=(0,)*self.n
        self.one=self.scalar(1)
        self.zeta=self.reduce({(1,0):1})
        self.u=self.reduce({(0,1):1})
        self.table=[[[*self.reduce({(i//self.d+j//self.d,i%self.d+j%self.d):1})]
                      for j in range(self.n)] for i in range(self.n)]
    def scalar(self,s):return (s,)+(0,)*(self.n-1)
    def reduce(self,A):
        A=A.copy()
        p=self.p;d=self.d
        while any((i>=p-1 or j>=d) and s for (i,j),s in A.items()):
            i,j=max((i,j) for (i,j),s in A.items() if s and (i>=p-1 or j>=d))
            c=A.pop((i,j))
            if i>=p-1:
                for z in range(p-1):
                    a=(i-(p-1)+z,j)
                    A[a]=A.get(a,0)-c
            else:
                for z,v in enumerate(self.g):
                    a=(i,j-d+z)
                    A[a]=A.get(a,0)-c*v
        return tuple(A.get((i,j),0) for i in range(p-1) for j in range(d))
    def add(self,a,b):return tuple(x+y for x,y in zip(a,b))
    def scale(self,s,a):return tuple(s*x for x in a)
    def sub(self,a,b):return self.add(a,self.scale(-1,b))
    def sm(self,L):
        z=self.zero
        for a in L:z=self.add(z,a)
        return z
    def mul(self,a,b):
        z=[0]*self.n
        for i,x in enumerate(a):
            if not x:continue
            for j,y in enumerate(b):
                if not y:continue
                for l,v in enumerate(self.table[i][j]):
                    if v:z[l]+=x*y*v
        return tuple(z)
    def pow(self,a,n):
        s=self.one
        for _ in range(n):s=self.mul(s,a)
        return s
    def inv(self,x):
        M=[[F(v) for v in row]+[F(i==0)] for i,row in enumerate(
            zip(*(self.mul(x,tuple(int(i==j) for i in range(self.n))) for j in range(self.n))))]
        for j in range(self.n):
            k=next(i for i in range(j,self.n) if M[i][j])
            M[j],M[k]=M[k],M[j]
            d=M[j][j];M[j]=[v/d for v in M[j]]
            for i in range(self.n):
                if i!=j:
                    q=M[i][j]
                    M[i]=[x-q*y for x,y in zip(M[i],M[j])]
        ans=tuple(v[-1] for v in M)
        assert self.mul(ans,x)==self.one
        return ans

def replay(p,D,g,modulus=None):
    R=Algebra(p,g)
    L=(2*p-2)*D+1
    V=tuple(product(range(p),repeat=D))
    cand=[x for x in product(range(p),repeat=R.d) if any(x)][:L]
    assert len(cand)==L
    eps=[tuple(F(i) for i in x)+(0,)*(R.n-R.d) for x in cand]
    shifts=[[R.add(R.pow(R.zeta,j),R.scale(j,e)) for j in range(p)] for e in eps]
    pre=[[[R.pow(x,j) for j in range(p)] for x in a] for a in shifts]
    def lagrange(a,j):
        coef=[R.one]; d=R.one
        for i,u in enumerate(a):
            if i==j:continue
            c=[R.zero]*(len(coef)+1)
            for k,v in enumerate(coef):
                c[k]=R.sub(c[k],R.mul(u,v))
                c[k+1]=R.add(c[k+1],v)
            coef=c;d=R.mul(d,R.sub(a[j],u))
        di=R.inv(d)
        return [R.mul(w,di) for w in coef]
    pst=[list(zip(*(lagrange(a,j) for j in range(p)))) for a in shifts]
    outer=[lagrange(eps,j)[0] for j in range(L)]
    H=lcm(*(F(z).denominator for T in pst for row in T for x in row for z in x))
    E=lcm(*(F(z).denominator for x in outer for z in x))
    assert gcd(H,p)==gcd(E,p)==1
    integer=lambda a:tuple(int(F(x)) if F(x).denominator==1 else 1/0 for x in a)
    pst_int=[[[integer(R.scale(H,x)) for x in row] for row in T] for T in pst]
    out_int=[integer(R.scale(E,x)) for x in outer]
    pre=[[ [integer(x) for x in row] for row in T] for T in pre]
    scale=H**D*E
    assert gcd(scale,p)==1
    target,inner=2,2
    rg=Random(565912+p+D)
    C=[[[rg.randrange(-7,8) for u in V] for e in range(inner)] for t in range(target)]
    mm=lambda A,B:tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) for i,j in product(range(2),repeat=2))
    raw=lambda:tuple(rg.randrange(-5,6) for i in range(4))
    AB=[[(raw(),raw()) for u in V] for e in range(inner)]
    assert any(mm(a,b)!=mm(b,a) for E0 in AB for a,b in E0)
    data=[[mm(a,b) for a,b in q] for q in AB]
    vi={u:i for i,u in enumerate(V)}
    reduce_m=lambda a:tuple(x%modulus for x in a) if modulus else a
    def tensor(A,T):  # integer extension matrix in every coordinate
        A={i:j for i,j in zip(V,A)}
        for s in range(D):
            B={}
            for u in V:
                B[u]=reduce_m(R.sm(R.mul(T[u[s]][v],A[u[:s]+(v,)+u[s+1:]]) for v in range(p)))
            A=B
        res=[A[u] for u in V]
        assert all(isinstance(z,int) for y in res for z in y)
        return res
    def freq(T,S):
        a=[[tensor([R.scalar(x) for x in L0],T) for L0 in C0] for C0 in C]
        f=[[[*tensor([R.scalar(v[c]) for v in B0],T)] for c in range(4)] for B0 in data]
        return [[tensor([R.sm(R.mul(a[t][e][u],f[e][c][u]) for e in range(inner))
                         for u in range(len(V))],S) for c in range(4)] for t in range(target)]
    accum=[[[R.zero for u in V] for c in range(4)] for t in range(target)]
    for T,S,e0 in zip(pre,pst_int,out_int):
        h=freq(T,S)
        for t,c,u in product(range(target),range(4),range(len(V))):
            accum[t][c][u]=reduce_m(R.add(accum[t][c][u],R.mul(e0,h[t][c][u])))
    Fourier=[[R.pow(R.zeta,(i*j)%p) for j in range(p)] for i in range(p)]
    conj=[[R.pow(R.zeta,(-i*j)%p) for j in range(p)] for i in range(p)]
    df=freq(Fourier,conj)
    n=p**D; aa=pow(scale,-1,n);bb=(1-aa*scale)//n
    assert aa*scale+bb*n==1
    cnt=0
    for t,c,u in product(range(target),range(4),V):
        expected=sum(C[t][e][vi[a]]*data[e][vi[tuple((x-y)%p for x,y in zip(u,a))]][c]
                     for e in range(inner) for a in V)
        i=vi[u]
        assert accum[t][c][i]==reduce_m(R.scalar(scale*expected))
        assert df[t][c][i]==reduce_m(R.scalar(n*expected))
        assert reduce_m(R.add(R.scale(aa,accum[t][c][i]),R.scale(bb,df[t][c][i])))==reduce_m(R.scalar(expected))
        cnt+=1
    return dict(p=p,D=D,g=list(g),nodes=L,extension_dim=R.n, data_modulus=modulus,
                deformation_scale_bits=scale.bit_length(),scale_modp=scale%p,
                extra_paid_data_products=0,exact_coefficients=cnt)
out={"replays":[replay(2,3,(1,1,0)),replay(5,1,(2,0)),replay(7,1,(1,0),14)]}
Path(__file__).with_name("AUDIT-RR-CHARFREE-DEFORMED-CONVOLUTION-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
