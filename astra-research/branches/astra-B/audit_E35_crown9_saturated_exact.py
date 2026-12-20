"""Exact rational quadratic annihilator of crown9 under a hypothetical 26 terms."""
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
    l=9;n=17;p=65521;tt=time.monotonic();D=json.loads(Path('B-E35-CROWN9-SATURATED-QUADRICS-p65521.json').read_bytes());Q0=D['quadrics'];S=list(combinations_with_replacement(range(n),2));Nq=len(S)
    K,k=nmod_mat(Q0,p).nullspace();assert k==20
    # Basis over Q of the annihilator: the modular row reduction suggests
    # small rationals; direct exact rows below, not this guess, certify it.
    R=[[ff(frac(int(K[i,j]),p))for i in range(Nq)]for j in range(k)]
    Basis=fmpq_mat(R).transpose();assert Basis.rank()==20
    logs=[];allquad=[]
    for J in D['record'][:4]:
        seed=J['seed'];M,P,E=make(l,seed)
        F0=fmpq_mat(M.T.tolist())
        U,r=null(F0);assert F0*fmpq_mat(U).transpose()==fmpq_mat(170,len(U))
        assert r==156
        V=np.einsum('ai,abq->ibq',P,E,optimize=True)
        Q=[]
        for x in U:
            for a in range(10):
                B0=[[sum((int(V[i,b,a])*x[17*b+j]for b in range(10)if V[i,b,a] and x[17*b+j]),fmpq(0))for j in range(17)]for i in range(17)]
                W=[B0[i][j] if i==j else B0[i][j]+B0[j][i]for i,j in S]
                Q.append(W)
        assert fmpq_mat(Q)*Basis==fmpq_mat(len(Q),20)
        allquad.extend(Q)
        logs.append(dict(seed=seed,rank_exact=r,quad_rows=len(Q),identity_checks=len(Q)*20))
        print(logs[-1],time.monotonic()-tt,flush=True)
    # Rank 133 of the actual exact quadratic rows is witnessed modulo p.
    def fm(x):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
    H=nmod_mat([[fm(x)for x in Q]for Q in allquad],p)
    assert H.rank()==133
    def in_span(W):assert fmpq_mat(W)*Basis==fmpq_mat(len(W),20)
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
        expected=[[0,1,0,0,fmpq(7,9),fmpq(1,9)],[0,0,1,0,0,fmpq(-1,9)],[0,0,0,1,7,1]]
        assert rr==3 and C.tolist()[:3]==expected
        trials.append(label)
    Grad=[]
    for Q in allquad:
        assert sum(Q)==0
        row=[fmpq(0)]*n
        for (i,j),v in zip(S,Q,strict=True):row[i]+=v;row[j]+=v
        Grad.append(row)
    derivative_rank=fmpq_mat(Grad).rank();assert derivative_rank==16
    print('at mean local chart derivative rank',derivative_rank,flush=True)
    print('local quads exact',loc,len(W),trials,time.monotonic()-tt,flush=True)
    O=dict(rank_lower_if_contradiction=27,primes=[p],saturated_rank=156,quad_span=133,at_mean_jacobian_rank=derivative_rank,quad_annihilator=[list(map(str,Q))for Q in R],projection_checks=logs,four_distinct_quadrics=loc,color_wedge_constraints=len(W),name_local=trials,restricted_rref=[[str(x)for x in Q]for Q in expected],proof='Any nonzero centered u or v is a name contrast by disjoint differences. Color wedge forces a common name. y=0 then x=0; if y≠0, m=y/9, x=−y/8 and x²+7xy+y²=9y²/64 contradicts the third equation.')
    Path('B-E35-CROWN9-SATURATED-QUADRICS-EXACT.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':run()
