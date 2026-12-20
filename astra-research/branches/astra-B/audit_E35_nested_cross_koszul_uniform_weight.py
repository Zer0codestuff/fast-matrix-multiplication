"""Exact polynomial-minor Q lower bounds, uniformly for positive integer moment weight."""
from itertools import product,combinations
from random import Random
from math import comb
from pathlib import Path
from flint import nmod_mat,fmpz_mat,fmpz_poly,fmpq_poly
import json,time
PR=65521

def build(l,q,seed):
    rr=Random(seed);N=2*l;z=q//2
    X=[[rr.randrange(-5,6)for _ in range(N)]for _ in range(q)]
    A=list(combinations(range(q),z));B=list(combinations(range(q),z+1));K={U:i for i,U in enumerate(B)}
    G=[[0]*(len(A)*N)for _ in range(len(B)*N)];H=[r[:]for r in G]
    def insert(G,i,j,k,w):
        for t,V in enumerate(A):
            for a in range(q):
                if a in V:continue
                U=tuple(sorted((a,*V)));s=(-1)**U.index(a);G[K[U]*N+k][t*N+j]+=s*w*X[a][i]
    for i in range(N):insert(G,i,i,i,l-1);insert(H,i,i,i,1)
    for i,j in product(range(l),repeat=2):
        if i==j:continue
        X0=(i,i,l+j);Y0=(i,l+j,l+j)
        for k in range(3):insert(G,X0[k],X0[(k+1)%3],X0[(k+2)%3],1);insert(G,Y0[k],Y0[(k+1)%3],Y0[(k+2)%3],1)
    return G,H,X
def piv(A):
    B,k=nmod_mat(A,PR).rref();V=[next(j for j in range(len(A[0])) if B[i,j])for i in range(k)]
    return V
def verify_one(l,q,wanted,base,seed):
    G,H,X=build(l,q,seed);A=[[x+base*y for x,y in zip(a,b,strict=True)]for a,b in zip(G,H,strict=True)]
    V=piv(A)[:wanted]
    assert len(V)==wanted,(l,V,wanted)
    U=piv([[a[j]for a in A]for j in V]);assert len(U)==wanted
    def rg(A):return fmpz_mat([[A[i][j]for j in V]for i in U])
    B,C=rg(G),rg(H)
    # Exact Newton interpolation using the known degree bound.
    F=[(B+i*C).det()for i in range(wanted+1)];d=F[:];out=fmpq_poly([0]);p=fmpq_poly([1])
    for n in range(wanted+1):
        out+=p*d[0]
        if n==wanted:break
        d=[d[i+1]-d[i]for i in range(len(d)-1)];p=p*fmpq_poly([-n,1])/(n+1)
    P=fmpz_poly([int(v.numerator)for v in out.coeffs()]);assert out==fmpq_poly(P)
    for n in (-4,0,1,3,wanted+7):assert P(n)==(B+n*C).det()
    assert P.degree()<=wanted and P(base)!=0
    F=P.factor();rr=[]
    for f,k in F[1]:
        assert f.degree()>0
        # fmpz_poly.roots() is exact and only returns integral roots.
        rr.extend((int(z),int(w)*int(k))for z,w in f.roots()if z>0)
    return dict(l=l,q=q,minor=wanted,base=base,seed=seed,projection=X,rows=U,cols=V,degree=P.degree(),factor_content=str(F[0]),integer_factors=[([str(c)for c in f.coeffs()],k)for f,k in F[1]],positive_integer_roots=rr,rank_lower=(wanted+comb(q-1,q//2)-1)//comb(q-1,q//2))
def run():
    U=[];t=time.monotonic()
    for l,r in ((3,9),(4,13),(5,16),(6,19),(7,22),(8,25),(9,28)):
        S=[];exc=None
        for tt in range(4):
            q=5;s=65131+349*l+tt*3002
            try:J=verify_one(l,q,6*(r-1)+1,1,s)
            except AssertionError:continue
            R={z for z,w in J['positive_integer_roots']};exc=R if exc is None else exc&R;S.append(J)
            if not exc:break
        if not S:continue
        U.append(dict(l=l,rank_lower=r,positive_integer_exceptions=sorted(exc),minors=S))
        print({k:v if k!='minors' else [{t:a[t]for t in ('minor','degree','positive_integer_roots')}for a in v]for k,v in U[-1].items()},time.monotonic()-t,flush=True)
        Path('B-E35-NESTED-CROSS-KOSZUL-UNIFORM-WEIGHT.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':run()
