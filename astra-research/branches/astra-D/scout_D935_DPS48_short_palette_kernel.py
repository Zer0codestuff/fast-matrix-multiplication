#!/usr/bin/env python3
"""Find short polynomial rank-eight support annihilators; verify without Bareiss growth."""
from pathlib import Path
src=Path('verify_D934_DPS48_six_palette_residual_support.py').read_text()
i=src.index(' O=[]')
exec(src[:i].replace('def main():','def prepare():')+' return A0,B0,Den,P,G,I0,I1\n')
from random import Random
from math import gcd
from collections import Counter
import argparse

def rr(u,p):
    x,y,a,b=p,u,0,1
    while abs(y)*abs(y)>p//2:
        q=x//y
        x,y,a,b=y,x-q*y,b,a-q*b
    if b<0:y,b=-y,-b
    assert b and b*b<=p//2 and (u*b-y)%p==0 and gcd(y,b)==1,(u,p,y,b)
    return fmpq(y,b)

def evalmat(A,X,p):
    q=lambda a:int(a.numerator)*pow(int(a.denominator),-1,p)%p
    return np.einsum('md,mid->mi',X,A, optimize=False)%p

def plan(Y,p):
    q=lambda a:int(a.numerator)*pow(int(a.denominator),-1,p)%p
    A=Counter()
    for i,f in enumerate(Y.flat):A.update(f.to_dict().keys())
    mon=sorted(A); inds={m:i for i,m in enumerate(mon)}
    M=np.zeros((len(mon),Y.size),np.int64)
    for i,f in enumerate(Y.flat):
        for m,v in f.to_dict().items():M[inds[m],i]=q(v)
    def val(x,y):
        E=np.array([pow(x,a,p)*pow(y,b,p)%p for a,b in mon],np.int64)
        return (E@M%p).reshape(Y.shape)
    return val

def monomial_space(d,e):
    return [(i,j,k,l)for i,j in product(range(d+1),repeat=2)if i+j<=d
            for k,l in product(range(e+1),repeat=2)if k+l<=e]

def make_trial(A0,axis,P,number,spaces):
    rng=Random(2587710+axis);a=axis;b=(a+1)%3;c=(a+2)%3
    vals=[plan(Y,P)for Y in A0]
    sample=[]
    for count in range(number):
        while True:
            x,y,z,w=(rng.randrange(P)for _ in range(4))
            U=vals[a](x,y).reshape(33,4,4);V=vals[b](z,w).reshape(33,4,4)
            # All identities with respect to the remaining vertex are checked symbolically below.
            W=vals[c](0,0).reshape(33,4,4);W[1:]*=-1
            X=np.einsum('hij,hkl,hmn->iljkmn',U,V,W)%P
            K,r=nmod_mat(256,16,X.reshape(16,-1).T.copy().reshape(-1).tolist(),P).rref()
            if r==8:
                sample.append(((x,y,z,w),np.array(K.tolist()[:8],np.int64)));break
    for ds in spaces:
        mon=monomial_space(*ds);N=len(mon)
        row=[]
        for (x,y,z,w),V in sample:
            E=np.array([pow(x,i,P)*pow(y,j,P)*pow(z,k,P)*pow(w,l,P)%P for i,j,k,l in mon],np.int64)
            row.extend((V[:,None,:]*E[None,:,None]%P).reshape(8,-1).tolist())
        mat=nmod_mat(len(row),16*N,[x for r in row for x in r],P)
        K0,n=mat.nullspace()
        K=np.array(K0.tolist(),np.int64)[:,:n].T.reshape(n,16*N)
        def spec(C):
            E=np.array([77**i*19**j*23**k*11**l%P for i,j,k,l in mon],np.int64)
            return np.einsum('i,kij->kj',E,C.reshape(n,N,16))%P
        E=spec(K) if n else np.empty((0,16),np.int64)
        r=nmod_mat(n,16,E.reshape(-1).tolist(),P).rank() if n else 0
        print('degree',axis,P,ds,'kernel polynomials',n,'support',r,flush=True)
        if r==8:
            R,f=nmod_mat(16,n,E.T.copy().reshape(-1).tolist(),P).rref();assert f==8
            ids=[next(j for j in range(n)if R[i,j])for i in range(f)]
            return mon,K[ids],n
    return None

def exact_check(A0,B0,axis,mon,K):
    a=axis;b=(a+1)%3;c=(a+2)%3
    def lift(Y,d):
        return [[S.from_dict({((*m,0,0)if d==0 else (0,0,*m)):v for m,v in f.to_dict().items()})for f in r]for r in Y]
    U,V=lift(A0[a],0),lift(A0[b],1)
    singles=[S.from_dict({m:1})for m in mon]
    L=[[sum((v[16*h+i]*f for h,f in enumerate(singles) if v[16*h+i]),S.constant(0))for i in range(16)]for v in K]
    k=0
    for h in range(8):
        LL=np.array(L[h],object).reshape(4,4)
        for j,k0 in product(range(4),repeat=2):
            z=[]
            for g in range(33):
                z.append(sum((LL[i,l]*U[g][4*i+j]*V[g][4*k0+l] for i,l in product(range(4),repeat=2)if LL[i,l]),S.constant(0))*(-1 if g else 1))
            for w in B0[c]:
                assert not sum((a0*b0 for a0,b0 in zip(w,z)if a0 and b0),S.constant(0)),(axis,h,j,k0)
                k+=1
    return k,[[[{str(m):str(q)}for m,q in L0.to_dict().items()]for L0 in r]for r in L]

def solve(argv):
    a=argv.axis;A,B,Den,P,G,I0,I1=prepare()
    spaces=[(d,e)for d,e in [(0,0),(1,0),(0,1),(1,1),(2,0),(0,2),(2,1),(1,2),(2,2),(3,2),(2,3),(3,3)]if max(d,e)<=argv.degree]
    o=make_trial(A,a,1009,argv.samples,spaces)
    if not o:return
    mon,k,n=o
    ds=(max(i+j for i,j,k,l in mon),max(k+l for i,j,k,l in mon))
    m,k2,n2=make_trial(A,a,1013,argv.samples,[ds]);assert mon==m and n==n2
    P0=1009*1013;K=[]
    for v,w in zip(k,k2):
        K.append([rr((int(x)+1009*((int(y)-int(x))*pow(1009,-1,1013)%1013))%P0,P0) for x,y in zip(v,w)])
    n0,L=exact_check(A,B,a,mon,K)
    st=json.dumps(dict(axis=a,polynomial_annihilator_bidegree=ds,module_dimension=n,exact_annihilation_zero=n0,annihilators=L),indent=2)+'\n'
    f='verify-D935-DPS48-palette-kernel-axis-'+str(a)+'.json';Path(f).write_text(st)
    print(f,hashlib.sha256(st.encode()).hexdigest(),n0,flush=True)
if __name__=='__main__':
    p0=argparse.ArgumentParser()
    p0.add_argument('axis',type=int);p0.add_argument('--samples',type=int,default=128);p0.add_argument('--degree',type=int,default=3)
    solve(p0.parse_args())
