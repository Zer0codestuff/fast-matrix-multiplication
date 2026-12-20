#!/usr/bin/env python3
"""Materialize fully activated, width-two Strassen slice as rational Laurent maps."""
from speedup import H,K,t,src,val,unit,invert,transpose,mul,inverse_basis,eye,verify
import sympy as sp
from itertools import product,combinations
import json

T=sp.Symbol('t');e=sp.Symbol('e')
def fe(f):return K.from_expr(sp.cancel(f))
def cols(A,ids):return [[R[j]for j in ids]for R in A]
def rows(A,ids):return [A[i]for i in ids]
def mat_sub(A,B):return [[x-y for x,y in zip(U,V)]for U,V in zip(A,B)]

def build(z):
    D,W,T0=src('strassen');order=z['orientation'];W=[tuple(P[i]for i in order)for P in W]
    tgt={tuple(I[i]for i in order):v for I,v in T0.items()}
    n=4;r=len(W);I=z['common_basis'];J=z['updated_gates'];E=[i for i in range(r)if i not in I+J];assert len(E)==1
    A=[[P[0].get(i,K.zero)for P in W]for i in range(n)]
    B=[[P[1].get(i,K.zero)for P in W]for i in range(n)]
    Ai,_=invert(cols(A,I));Bi,_=invert(cols(B,I));U=mul(Ai,cols(A,J+E));V=mul(Bi,cols(B,J+E))
    l=list(sp.symbols('l0:4'))
    lam=sp.diag(*l)
    u=sp.Matrix([[a.as_expr()for a in M]for M in U]);v=sp.Matrix([[a.as_expr()for a in M]for M in V])
    x=u[:,2];y=v[:,2];F=u[:,:2];G=v[:,:2];p=z['pivots']
    h=(1+e*(y.T*lam*x)[0])*(G.T*lam*F)-e*(G.T*lam*x)*(y.T*lam*F)
    d=dict((l[i],m*T**a)for i,m,a in zip(z['free'],z['free_signs'],z['free_exponents']))
    eq=[sp.factor(h[i,j].subs(d))for i,j in [(0,1),(1,0)]]
    sol=sp.solve(eq,[l[i]for i in p],dict=True)
    print(order,'solutions',len(sol),'equations',eq,flush=True)
    for S in sol:
        if not all(l[i] in S for i in p):continue
        L=[d[i] if i in d else S[i].subs(d)for i in l]
        if any(x.has(sp.sqrt) for x in L):continue
        try:
            LL=[fe(f.subs(e,T**9))for f in L]
        except (ValueError,TypeError):
            continue
        if not all(unit(x)for x in LL):continue
        if any(fe(f.subs(S).subs(e,T**9)) for f in eq):continue
        # The base scratch proof is deliberately rebuilt in integer rational functions.
        M=[[K(int(i==j))/LL[i]+t**9*U[i][2]*V[j][2]for j in range(n)]for i in range(n)]
        Mi,d0=invert(M)
        UJ=cols(U,[0,1]);VJ=cols(V,[0,1]);H0=mul(mul(transpose(VJ),Mi),UJ)
        assert not H0[0][1] and not H0[1][0]
        if not all(unit(H0[i][i])for i in range(2)):continue
        d0=[K.zero]*r
        for i,k in enumerate(I):d0[k]=1/LL[i]
        for i,k in enumerate(J):d0[k]=-1/H0[i][i]
        d0[E[0]]=t**9
        assert all(unit(x)for x in d0)
        M=mul([[d0[j]*U0[j]for j in range(r)]for U0 in A],transpose(B))
        AA=BB=None
        for U0,V0 in product(combinations(range(n),2),repeat=2):
            Mi,piv=invert(cols(rows(M,U0),V0))
            if not unit(piv):continue
            X=cols(M,V0);Y=mul(Mi,rows(M,U0))
            assert mul(X,Y)==M
            AA=X;BB=transpose(Y);break
        assert AA is not None
        A=[x+y for x,y in zip(A,AA)];B=[x+y for x,y in zip(B,BB)]
        d1=d0+[-K.one]*2;N=r+2
        # Pair a left null row of B with a right null row of A using diag(d)^-1.
        def null(X):
            I,Xi,pd=inverse_basis(X)
            J=[j for j in range(N)if j not in I];U=mul(Xi,cols(X,J));Y=[]
            for j,k in enumerate(J):
                y=[K.zero]*N;y[k]=K.one
                for a,p0 in enumerate(I):y[p0]=-U[a][j]
                Y.append(y)
            assert all(not q for row in mul(X,transpose(Y))for q in row)
            return Y
        X=null(B);Y=null(A);G=mul([[u/v for u,v in zip(row,d1)]for row in X],transpose(Y))
        pp=[(len(v.numer)+len(v.denom),i,j)for i,row in enumerate(G)for j,v in enumerate(row)if unit(v)]
        assert pp
        _,i,j=min(pp);X=[u/v/G[i][j]for u,v in zip(X[i],d1)];Y=[u/v for u,v in zip(Y[j],d1)]
        assert sum(u*v*w for u,v,w in zip(X,Y,d1))==1
        L=max(1,1-min(val(x)for x in X+Y if x));x=t**L;z=x**-2
        W1=[]
        for j in range(N):
            A0={i:A[i][j]for i in range(n)if A[i][j]};B0={i:B[i][j]for i in range(n)if B[i][j]}
            if X[j]:A0[n]=x*X[j]
            if Y[j]:B0[n]=x*Y[j]
            C=dict(W[j][2])if j<r else {}
            C[n]=z*d1[j];W1.append([A0,B0,C])
        shape=[5]*3;target={**tgt,(4,4,4):1}
        C,con=verify(W1,shape,target)
        out=dict(source='strassen',orientation=order,source_shape=[4]*3,source_slots=7,paid_slice=2,recovered_slice=1,actual_dimensions=shape,slots=9,all_leading_equations=125,coefficient_contributions=con,pivot=I,terms=C,target=[[i,j,k,w]for (i,j,k),w in sorted(target.items())],full_source_weight_functions=[str(u)for u in d0])
        path=H/f'speedup-strassen-reduced-{"".join(map(str,order))}.json';path.write_text(json.dumps(out,separators=(',',':'))+'\n')
        print('VERIFIED REDUCED SLICE',path.name,out['full_source_weight_functions'],flush=True)
        return
    raise RuntimeError('no closed root passed exact reactivation')

if __name__=='__main__':
    for p in sorted(H.glob('simultaneous-strassen-2-[012][012][012].json')):build(json.loads(p.read_text()))
