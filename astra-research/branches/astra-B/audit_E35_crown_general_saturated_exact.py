"""Exact rational quadratic annihilator of unweighted crown under a hypothetical 26 terms."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from fractions import Fraction as F
import numpy as np
from flint import nmod_mat,fmpq_mat,fmpq
import sys,time,json
from audit_E35_crown9_saturated_quadrics import make
from reconstruct_DPS48_full_tangent import frac

def ff(v):return fmpq(v.numerator,v.denominator)
def null(M):
    R,k=M.rref();n=R.ncols();P=[next(j for j in range(n)if R[i,j])for i in range(k)];S=[]
    for j in sorted(set(range(n))-set(P)):
        W=[fmpq(0)]*n;W[j]=fmpq(1)
        for t,i in enumerate(P):W[i]=-R[t,j]
        S.append(W)
    return S,k
def symprod(A,B,S):
    return [A[i]*B[j] if i==j else A[i]*B[j]+A[j]*B[i]for i,j in S]
def run():
    l=int(sys.argv[1])if len(sys.argv)>1 else 12;n=2*l-1;p=65521;p2=65497;r0=16*l+12;z0=2*l+2;td=n*(n+1)//2-z0;tt=time.monotonic();D=json.loads(Path(f'B-E35-CROWN{l}-SATURATED-QUADRICS-p65521.json').read_bytes());Q0=D['quadrics'];S=list(combinations_with_replacement(range(n),2));Nq=len(S)
    K,k=nmod_mat(Q0,p).nullspace();assert k==z0
    # Basis over Q of the annihilator: the modular row reduction suggests
    # small rationals; direct exact rows below, not this guess, certify it.
    D2=json.loads(Path(f'B-E35-CROWN{l}-SATURATED-QUADRICS-p{p2}.json').read_bytes());K2,k2=nmod_mat(D2['quadrics'],p2).nullspace();assert k2==k
    up=pow(p,-1,p2)
    R=[]
    for j in range(k):
        V=[]
        for i in range(Nq):
            a=int(K[i,j]);b=int(K2[i,j]);m=a+p*((b-a)*up%p2)
            V.append(ff(frac(m,p*p2)))
        R.append(V)
    Basis=fmpq_mat(R).transpose();assert Basis.rank()==z0
    logs=[];allquad=[]
    for J in D['record'][:next(i+1 for i,J in enumerate(D['record'])if J['quad_span']==td)]:
        seed=J['seed'];M,P,E=make(l,seed)
        F0=fmpq_mat(M.T.tolist())
        U,r=null(F0);assert F0*fmpq_mat(U).transpose()==fmpq_mat(10*n,len(U))
        assert r==r0
        V=np.einsum('ai,abq->ibq',P,E,optimize=True)
        Q=[]
        for x in U:
            for a in range(10):
                B0=[[sum((int(V[i,b,a])*x[n*b+j]for b in range(10)if V[i,b,a] and x[n*b+j]),fmpq(0))for j in range(n)]for i in range(n)]
                W=[B0[i][j] if i==j else B0[i][j]+B0[j][i]for i,j in S]
                Q.append(W)
        assert fmpq_mat(Q)*Basis==fmpq_mat(len(Q),z0)
        allquad.extend(Q)
        logs.append(dict(seed=seed,rank_exact=r,quad_rows=len(Q),identity_checks=len(Q)*z0))
        print(logs[-1],time.monotonic()-tt,flush=True)
    # Rank 133 of the actual exact quadratic rows is witnessed modulo p.
    def fm(x):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
    H=nmod_mat([[fm(x)for x in Q]for Q in allquad],p)
    assert H.rank()==td
    def in_span(W):assert fmpq_mat(W)*Basis==fmpq_mat(len(W),z0)
    Z=[[fmpq(int(i==j))for j in range(n)]for i in range(n)]
    A=Z[:l-1]+[[sum(Z[i][j]for i in range(l-1,n))-sum(Z[i][j]for i in range(l-1))for j in range(n)]]
    B=Z[l-1:];m=[sum(z[j]for z in B)/l for j in range(n)]
    U=[[a-u for a,u in zip(z,m,strict=True)]for z in A];V=[[a-u for a,u in zip(z,m,strict=True)]for z in B]
    loc=[]
    for X in (U,V):
        XW=[]
        for (i,j),(k,m0) in combinations(combinations(range(l),2),2):
            if len({i,j,k,m0})!=4:continue
            R0=[a-b for a,b in zip(X[i],X[j],strict=True)];T0=[a-b for a,b in zip(X[k],X[m0],strict=True)]
            XW.append(symprod(R0,T0,S))
        loc.append(len(XW));in_span(XW)
    W=[]
    for i,j in combinations(range(l),2):
        W.append([a-b for a,b in zip(symprod(U[i],V[j],S),symprod(U[j],V[i],S),strict=True)])
    in_span(W)
    # Restrict to a common label. All 17 coordinates become linear in (m,x,y).
    trials=[]
    for label in range(l):
        x=[fmpq(int(i==label))-fmpq(1,l)for i in range(l)]
        A=[[1,x[i],0]for i in range(l-1)]+[[1,0,x[i]]for i in range(l)]
        RT=[symprod(A[i],A[j],list(combinations_with_replacement(range(3),2)))for i,j in S]
        V0=fmpq_mat(allquad)*fmpq_mat(RT)
        C,rr=V0.rref()
        # Monomial order m², mx, my, x², xy, y².
        expected=[[0,1,0,0,fmpq(l-2,l),fmpq(1,l)],[0,0,1,0,0,fmpq(-1,l)],[0,0,0,1,l-2,1]]
        assert rr==3 and C.tolist()[:3]==expected
        trials.append(label)
    Grad=[]
    for Q in allquad:
        assert sum(Q)==0
        row=[fmpq(0)]*n
        for (i,j),v in zip(S,Q,strict=True):row[i]+=v;row[j]+=v
        Grad.append(row)
    derivative_rank=fmpq_mat(Grad).rank();assert derivative_rank==2*l-2
    print('at mean local chart derivative rank',derivative_rank,flush=True)
    print('local quads exact',loc,len(W),trials,time.monotonic()-tt,flush=True)
    O=dict(rank_lower_if_contradiction=r0//6+1,primes=[p],saturated_rank=r0,quad_span=td,at_mean_jacobian_rank=derivative_rank,quad_annihilator=[list(map(str,Q))for Q in R],projection_checks=logs,four_distinct_quadrics=loc,color_wedge_constraints=len(W),name_local=trials,restricted_rref=[[str(x)for x in Q]for Q in expected],proof='Any nonzero centered u or v is a name contrast by disjoint differences. Color wedge forces a common name. y=0 then x=0; if y≠0, m=y/l, x=−y/(l−1) and x²+(l−2)xy+y²=l y²/(l−1)² contradicts the third equation.')
    Path(f'B-E35-CROWN{l}-SATURATED-QUADRICS-EXACT.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':run()
