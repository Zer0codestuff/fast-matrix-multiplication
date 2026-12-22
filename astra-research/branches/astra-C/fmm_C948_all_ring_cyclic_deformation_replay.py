#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from math import lcm

class Alg:
    def __init__(self,p,poly):
        self.p=p;self.d=len(poly);self.s=p-1;self.dim=self.d*self.s
        self.zero=(0,)*self.dim;self.one=self.basis(0,0)
        self.zeta=(self.basis(1,0) if self.s>1 else self.scale(-1,self.one))
        def red(n,f):
            k=len(f);a=[0]*max(k,n+1);a[n]=1
            for j in range(len(a)-1,k-1,-1):
                for i,b in enumerate(f):a[j-k+i]-=a[j]*b
            return a[:k]
        self.mulbase={}
        for i,j in product(range(self.dim),repeat=2):
            z=red(i%self.s+j%self.s,[1]*self.s)
            u=red(i//self.s+j//self.s,poly)
            self.mulbase[i,j]=[(a*self.s+b,x*y) for a,x in enumerate(u) for b,y in enumerate(z) if x*y]
    def basis(self,a,b):return tuple(int(i==b*self.s+a) for i in range(self.dim))
    def add(self,x,y):return tuple(a+b for a,b in zip(x,y))
    def scale(self,c,x):return tuple(c*a for a in x)
    def sub(self,x,y):return self.add(x,self.scale(-1,y))
    def mul(self,x,y):
        out=[0]*self.dim
        for i,a in enumerate(x):
            if not a:continue
            for j,b in enumerate(y):
                if not b:continue
                for k,c in self.mulbase[i,j]:out[k]+=a*b*c
        return tuple(out)
    def powers(self,x,n):
        out=[self.one]
        for j in range(1,n):out.append(self.mul(out[-1],x))
        return out
    def inv(self,x):
        M=[[F(0)]*(self.dim+1) for i in range(self.dim)]
        M[0][-1]=1
        for j in range(self.dim):
            z=self.mul(x,tuple(int(k==j) for k in range(self.dim)))
            for i in range(self.dim):M[i][j]=F(z[i])
        for j in range(self.dim):
            pivot=next(i for i in range(j,self.dim) if M[i][j])
            M[j],M[pivot]=M[pivot],M[j]
            s=M[j][j];M[j]=[x/s for x in M[j]]
            for i in range(self.dim):
                if i==j:continue
                t=M[i][j]
                if t:M[i]=[x-t*y for x,y in zip(M[i],M[j])]
        out=tuple(row[-1] for row in M)
        assert self.mul(x,out)==self.one
        assert all(v.denominator%self.p for v in out)
        return out
    def eps(self,i):
        return tuple((i//self.p**b)%self.p if not a else 0 for b in range(self.d) for a in range(self.s))
    def interpolation(self,roots):
        out=[]
        for i,a in enumerate(roots):
            poly=[self.one];d=self.one
            for j,b in enumerate(roots):
                if i==j:continue
                d=self.mul(d,self.sub(a,b))
                c=[self.zero]*(len(poly)+1)
                for k,x in enumerate(poly):
                    c[k]=self.sub(c[k],self.mul(x,b))
                    c[k+1]=self.add(c[k+1],x)
                poly=c
            di=self.inv(d)
            out.append([self.mul(x,di) for x in poly])
        return list(map(list,zip(*out)))

def main(p,r,g):
    A=Alg(p,g)
    coords=list(product(range(p),repeat=r))
    def transform(f,M):
        f=f.copy()
        for d in range(r):
            new={}
            for S in coords:
                total=A.zero
                for z in range(p):
                    U=S[:d]+(z,)+S[d+1:]
                    total=A.add(total,A.mul(M[S[d]][z],f[U]))
                new[S]=total
            f=new
        return f
    a=[{d:A.scale((7+17*sum((x+1)*(i+1) for i,x in enumerate(d))+j*61)%19-9,A.one) for d in coords} for j in range(2)]
    b=[{d:A.scale((13+11*sum((x+2)*(i+1) for i,x in enumerate(d))+j*35)%29-14,A.one) for d in coords} for j in range(2)]
    direct={}
    for S in coords:
        t=A.zero
        for U in coords:
            V=tuple((s-u)%p for s,u in zip(S,U))
            for j in range(2):t=A.add(t,A.mul(a[j][U],b[j][V]))
        direct[S]=t
    def pointwise(M):
        a1=[transform(f,M) for f in a];b1=[transform(f,M) for f in b]
        return {s:A.add(A.mul(a1[0][s],b1[0][s]),A.mul(a1[1][s],b1[1][s])) for s in coords}
    def den(x):return lcm(*(F(j).denominator for j in x))
    eps=[A.eps(i+1) for i in range((2*p-2)*r+1)]
    assert len(set(eps))==len(eps) and A.zero not in eps
    le=A.interpolation(eps)[0]
    block=[];dens=[]
    for e in eps:
        roots=[A.add(z,A.scale(i,e)) for i,z in enumerate(A.powers(A.zeta,p))]
        V=[A.powers(x,p) for x in roots];W=A.interpolation(roots)
        d=lcm(*(den(z) for row in W for z in row))
        dens.append(d**r)
        W=[[A.scale(d,z) for z in row] for row in W]
        block.append(transform(pointwise(V),W))
    B=lcm(*(den(A.scale(F(1,d),a)) for d,a in zip(dens,le)))
    assert B%p
    weighted=[A.scale(F(B,d),a) for d,a in zip(dens,le)]
    assert all(den(x)==1 for x in weighted)
    via={}
    for s in coords:
        t=A.zero
        for w,g in zip(weighted,block):t=A.add(t,A.mul(w,g[s]))
        via[s]=t
    four=transform(pointwise(A.powers(A.zeta,p) and
                              [A.powers(x,p) for x in A.powers(A.zeta,p)]),
                   [A.powers(x,p) for x in A.powers(A.powers(A.zeta,p)[p-1],p)])
    pp=p**r
    for s in coords:
        assert via[s]==A.scale(B,direct[s])
        assert four[s]==A.scale(pp,direct[s])
        aa=pow(B,-1,pp);bb=(1-aa*B)//pp
        assert A.add(A.scale(aa,via[s]),A.scale(bb,four[s]))==direct[s]
    print(f"p={p} r={r} D rank={A.dim} parameter nodes={len(eps)} coordinates={len(coords)} Bbits={B.bit_length()} p-unit={B%p}")
if __name__=="__main__":
    main(2,3,[1,1,0])
    main(3,2,[1,2,0])
    main(5,1,[2,0])
    print("ALL PASS")

