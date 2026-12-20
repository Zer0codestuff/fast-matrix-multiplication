"""One fixed two-disjoint-repeated-label 162-minor for crown9 and all positive integer weights."""
from itertools import product,combinations
from random import Random
from pathlib import Path
from flint import nmod_mat,fmpz_mat,fmpz_poly,fmpq_poly
import json,time,sys
def build(l,seed):
    rr=Random(seed);N=2*l;X=[[rr.randrange(-5,6)for _ in range(N)]for _ in range(5)]
    for R in X:R[1]=R[0];R[l+1]=R[l];R[3]=R[2];R[l+3]=R[l+2]
    A=list(combinations(range(5),2));B=list(combinations(range(5),3));J={U:i for i,U in enumerate(B)}
    G=[[0]*(10*N)for _ in range(10*N)];H=[r[:]for r in G]
    def insert(Y,i,j,k,w):
        for t,V in enumerate(A):
            for a in range(5):
                if a in V:continue
                U=tuple(sorted((a,*V)));s=(-1)**U.index(a);Y[J[U]*N+k][t*N+j]+=s*w*X[a][i]
    for i in range(N):insert(G,i,i,i,l-1);insert(H,i,i,i,1)
    for i,j in product(range(l),repeat=2):
        if i==j:continue
        X0=(i,i,l+j);Y0=(i,l+j,l+j)
        for k in range(3):insert(G,X0[k],X0[(k+1)%3],X0[(k+2)%3],1);insert(G,Y0[k],Y0[(k+1)%3],Y0[(k+2)%3],1)
    return G,H,X
def piv(A):
    B,k=nmod_mat(A,65521).rref();V=[next(j for j in range(len(A[0]))if B[i,j])for i in range(k)]
    return V
def go(l):
    R=[];tt=time.monotonic();want={4:70,5:91,6:111,7:130,8:146}.get(l,16*l+18)
    for seed in range(129085,129125):
        G,H,X=build(l,seed);A=[[x+y for x,y in zip(a,b,strict=True)]for a,b in zip(G,H,strict=True)]
        V=piv(A)[:want]
        if len(V)<want:continue
        U=piv([[a[j]for a in A]for j in V]);assert len(U)==want
        def rg(A):return fmpz_mat([[A[i][j]for j in V]for i in U])
        M,N=rg(G),rg(H)
        deg=12*l # direction H block-diagonal, rank at most 6 per variable
        F=[(M+i*N).det()for i in range(deg+1)];d=F[:];out=fmpq_poly([0]);p=fmpq_poly([1])
        for k in range(deg+1):
            out+=p*d[0]
            if k==deg:break
            d=[d[i+1]-d[i]for i in range(len(d)-1)];p=p*fmpq_poly([-k,1])/(k+1)
        P=fmpz_poly([int(v.numerator)for v in out.coeffs()]);assert out==fmpq_poly(P)
        assert P(-3)==(M-3*N).det() and P(deg+11)==(M+(deg+11)*N).det()
        assert P(1)
        fact=P.factor();roots=[int(r)for r,m in P.roots()if r>0]
        u=dict(l=l,seed=seed,degree=P.degree(),positive_integer_roots=roots,projection=X,rows=U,cols=V,factor_content=str(fact[0]),integer_factors=[([str(x)for x in q.coeffs()],k)for q,k in fact[1]])
        R.append(u);inter=set.intersection(*(set(u['positive_integer_roots'])for u in R))
        print(l,seed,'degree',P.degree(),'positive roots',roots,'intersection',sorted(inter),tt,time.monotonic()-tt,flush=True)
        Path(f'B-E35-CROWN{l}-WEIGHTED-DOUBLE-DUPLICATE-UNIFORM-RANK.json').write_text(json.dumps(R,separators=(',',':'))+chr(10))
        if not inter:return
if __name__=='__main__':go(int(sys.argv[1])if len(sys.argv)>1 else 9)
