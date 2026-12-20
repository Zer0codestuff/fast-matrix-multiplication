"""Uniform q5 crown Koszul lower bound through a fixed aggregate-kernel minor."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from fractions import Fraction as F
import numpy as np
from flint import nmod_mat,fmpq_poly
import sympy as s
import json,time,sys
from audit_E35_crown_koszul_lowrank_update import base
def main():
    l=s.symbols('l');E=base();Li=lambda v:s.Matrix(10,10,lambda i,j:sum(int(E[k,i,j])*v[k]for k in range(5)))
    I=s.eye(5);X,Y,GA,GB=[I[:,j]for j in range(4)]
    K=Li((l-1)*X+GB-Y).row_join(-Li(X+Y)).col_join((-Li(X+Y)).row_join(Li((l-1)*Y+GA-X)))
    V=K.nullspace();assert len(V)==4
    W=[]
    for T in V:
        D=s.lcm([s.denom(s.cancel(v))for v in T]);W.append([s.factor(v*D)for v in T])
    N=s.Matrix(W).T;assert all(s.expand(v)==0 for v in K*N)
    pos=next(i for i in combinations(range(20),4)if s.factor(N[list(i),:].det())!=0)
    print('canonical kernel',N.T,flush=True)
    # Generic block rank16 needs one exact 16×16 minor without positive
    # integer roots; choose the row/col pivots at a small specialization.
    p=65521;M=nmod_mat([[int(z.subs(l,9)) for z in R]for R in K.tolist()],p);F,r=M.rref();assert r==16
    co=[next(j for j in range(20)if F[i,j])for i in range(16)]
    R,ksmall=nmod_mat([[int(K[i,j].subs(l,9))for i in range(20)]for j in co],p).rref();assert ksmall==16
    ro=[next(j for j in range(20)if R[i,j])for i in range(16)]
    d0=s.factor(K[ro,co].det(method='domain-ge'));local_ro=ro[:];local_co=co[:];print('local rank det',d0,'nullspace minor',s.factor(N[list(pos),:].det()),flush=True)
    def wedge2(S):
        I=list(combinations(range(5),2))
        return s.Matrix(10,10,lambda i,j:S[list(I[i]),list(I[j])].det())
    for seed in range(13585,13600):
        rr=Random(seed);m=7
        A=[s.Matrix([rr.randrange(-2,3)for _ in range(5)])for i in range(m)]
        B=[s.Matrix([rr.randrange(-2,3)for _ in range(5)])for i in range(m)]
        a=sum(A,s.zeros(5,1));b=sum(B,s.zeros(5,1));U=[];FF=[]
        for X,Y in zip(A,B,strict=True):
            S=next((Q for j in range(5) if (Q:=X.row_join(Y).row_join(a).row_join(b).row_join(I[:,j])).det()),None)
            if S is None:break
            W0=wedge2(S);W1=s.diag(W0,W0);Z=s.zeros(10)
            G=s.eye(10).row_join(Li(X)).row_join(Z).row_join(Z).col_join(Z.row_join(Z).row_join(s.eye(10)).row_join(Li(Y)))
            R=(W1*N).T*G
            U.append(R.applyfunc(s.expand));FF.append(S.tolist())
        if len(U)!=m:continue
        X=s.Matrix.vstack(*U)
        C=nmod_mat([[int(z.subs(l,9))for z in R]for R in X.tolist()],p);R,k=C.rref()
        if k<26:continue
        co=[next(j for j in range(40)if R[i,j])for i in range(26)]
        T,k0=nmod_mat([[int(X[i,j].subs(l,9))for i in range(4*m)]for j in co],p).rref();assert k0==26
        ro=[next(j for j in range(4*m)if T[i,j])for i in range(26)]
        S=X[ro,co]
        d=s.factor(S.det(method='domain-ge'))
        factors=s.factor_list(d)[1]
        roots=[(-S0.as_poly(l).nth(0)/S0.as_poly(l).nth(1))for S0,k in factors if S0.as_poly(l).degree()==1]
        E0=[k for k in roots if k.is_integer and k>=9]
        print('aggregate det',seed,'degree',s.Poly(d,l).degree(),'factors',factors,'exceptions',E0,flush=True)
        if E0:continue
        assert all(not (q.is_integer and q>=9)for q in roots)
        n0=s.factor(N[list(pos),:].det())
        H=dict(local_kernel=[[str(x)for x in Q]for Q in N.T.tolist()],local_minor=(str(d0),local_ro,local_co),kernel_minor=str(n0),seed=seed,seven_A=[list(map(int,X))for X in A],seven_B=[list(map(int,X))for X in B],aggregate_det=str(d),aggregate_factors=[(str(Q),w)for Q,w in factors],selected_rows=ro,selected_cols=co,uniform_l_range='l >=9')
        Path('B-E35-CROWN-LOWRANK-UPDATE-UNIFORM.json').write_text(json.dumps(H,indent=2,default=str)+'\n')
        return
if __name__=='__main__':main()
