"""Uniform cubic Hilbert bound for the weighted crown9 saturation equations."""
from pathlib import Path
from itertools import combinations,combinations_with_replacement
from collections import defaultdict
from flint import nmod_mat,fmpq,fmpq_mat,fmpq_poly,fmpz_poly
from fractions import Fraction as F
import numpy as np
from reconstruct_DPS48_full_tangent import frac
from audit_E35_crown_weight9_constant_local_hilbert import make
import sys,time,json
p=65521
def make_add(l):
    Q=list(combinations_with_replacement(range(2*l),2));J={v:i for i,v in enumerate(Q)};U0=[];U1=[]
    def mul(i,j,R):
        X=defaultdict(int)
        for k,w in R:
            X[J[tuple(sorted((i,k)))]]+=w
            X[J[tuple(sorted((j,k)))]]-=w
        return X
    def add(*R):
        D=defaultdict(int)
        for X in R:
            for i,v in X.items():D[i]+=v
        return [(i,x)for i,x in D.items()if x]
    for i,j in combinations(range(l),2):
        a,b=i+l,j+l
        for k in range(l):
            if k in (i,j):continue
            c=k+l
            # Constant relations, subset already used in make(l,2,g).
            U0.extend([add(mul(i,j,[(k,1)])),add(mul(a,b,[(c,1)])),
                       add(mul(a,b,[(k,1)]),mul(i,j,[(a,1),(b,1),(c,-1)])),
                       add(mul(i,j,[(c,1)]),mul(a,b,[(i,1),(j,1),(k,-1)]))])
            for m in range(k+1,l):
                if m in (i,j):continue
                U0.append(add(mul(i,j,[(c,1),(m+l,-1)])));U0.append(add(mul(a,b,[(k,1),(m,-1)])))
            # Each remaining row is (constant, coefficient of g).
            U1.extend([(add(mul(i,j,[(a,1),(b,1),(i,-1),(j,-1),(c,-2)])),add(mul(i,j,[(c,1)]))),
                       (add(mul(a,b,[(i,1),(j,1),(a,-1),(b,-1),(k,-2)])),add(mul(a,b,[(k,1)]))),
                       (add(mul(a,b,[(a,1),(b,1),(k,1)]),mul(i,j,[(c,-1)])),add(mul(a,b,[(k,-1)]))),
                       (add(mul(i,j,[(i,1),(j,1),(c,1)]),mul(a,b,[(k,-1)])),add(mul(i,j,[(c,-1)])))])
    return U0,U1
def fm(z):return int(z.numerator)*pow(int(z.denominator),-1,p)%p
def ff(z):return fmpq(z.numerator,z.denominator)
def main(l):
    n=2*l;Q,V=make(l,2,l+1);B=list(combinations_with_replacement(range(n),3));P={u:i for i,u in enumerate(B)}
    R=np.zeros((len(V)*n,len(B)),dtype=np.int64);idx=[]
    for k in range(n):
        co=[P[tuple(sorted((*u,k)))]for u in Q];idx.append(co);R[k*len(V):(k+1)*len(V),co]=V
    H,r=nmod_mat(R.tolist(),p).nullspace();print('constant cubic quotient dimension',r,flush=True)
    N=[[ff(frac(int(H[i,j]),p))for j in range(r)]for i in range(len(B))]
    assert fmpq_mat(N).rank()==r
    U0,U1=make_add(l)
    def row(W,J):
        return [sum((c*N[J[i]][j]for i,c in W),fmpq(0))for j in range(r)]
    for T in idx:
        for W in U0:assert not any(row(W,T))
    Q0=[];Q1=[];meta=[]
    for k,T in enumerate(idx):
        for i,(V,W)in enumerate(U1):
            X,Y=row(V,T),row(W,T)
            if any(X)or any(Y):Q0.append(X);Q1.append(Y);meta.append((k,i))
    A=nmod_mat([[fm(x+(l+1)*y)for x,y in zip(X,Y,strict=True)]for X,Y in zip(Q0,Q1,strict=True)],p)
    D,d=A.rref();C=[next(j for j in range(r)if D[i,j])for i in range(d)]
    S,k=nmod_mat([[int(A[i,j])for i in range(len(Q0))]for j in C],p).rref();assert k==d
    U=[next(j for j in range(len(Q0))if S[i,j])for i in range(d)]
    # Fewer rows suffice: quotient ≤ r-d1.
    target=(16*l+18)//6
    d1=r-target+1;assert d>=d1>0
    C=C[:d1]
    RR,rr=nmod_mat([[int(A[i,j])for i in range(len(Q0))]for j in C],p).rref();assert rr==d1
    U=[next(j for j in range(len(Q0))if RR[i,j])for i in range(d1)]
    M=fmpq_mat([[Q0[i][j]for j in C]for i in U]);P0=fmpq_mat([[Q1[i][j]for j in C]for i in U])
    values=[(M+a*P0).det()for a in range(d1+1)];W=fmpq_poly([]);f=fmpq_poly([1]);T=values
    for a in range(d1+1):
        W+=f*T[0]
        if a==d1:break
        T=[y-x for x,y in zip(T,T[1:])];f=f*fmpq_poly([-a,1])/(a+1)
    fact=W.factor();roots=[]
    for q,s in fact[1]:
        if q.degree()==1:roots.append(str(-q[0]/q[1]))
    assert W(l+1) and not any(F(t).denominator==1 and F(t)>=l+1 for t in roots)
    print(l,'minor',d1,'degree',W.degree(),'constant rank',len(B)-r,'quotient ≤',r-d1,'factor',[(str(w),m)for w,m in fact[1]],flush=True)
    E=dict(l=l,p=p,degree3_total=len(B),constant_rank=len(B)-r,constant_quotient=r,constant_rows_checked=len(U0)*len(idx),rank_additional=d1,cubic_quotient_at_most=r-d1,rows=[meta[i]for i in U],cols=C,determinant=[str(v)for v in W.coeffs()],factors=[([str(a)for a in P.coeffs()],n)for P,n in fact[1]],integer_roots=roots)
    Path(f'B-E35-CROWN{l}-WEIGHTED-DUPLICATE-UNIFORM-HILBERT.json').write_text(json.dumps(E,indent=2)+chr(10))
if __name__=='__main__':main(int(sys.argv[1])if len(sys.argv)>1 else 9)
