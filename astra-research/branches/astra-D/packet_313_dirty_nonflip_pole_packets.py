"""Finite exact Laurent packet limits at s=0 and infinity, and star-rank rewrites."""
from collections import defaultdict, Counter
from itertools import product,combinations
from fractions import Fraction as Q
from pathlib import Path
import math,json
import sympy as sp
from sympy import Matrix
from packet_313_dirty_nonflip_family import pull,sc,score
from audit_F_DPS201_full_rational_poles import regularize
from audit_F_DPS201_reparam_local_diagonal import K,u,zero,one,ff
from packet_18_saturated_segre_lifts import smith
from packet_18_residue import val3
from verify_tensor import read,check

def project(v,idx):return [v[i] for i in idx]
def normline(v):
    c=math.lcm(*(x.denominator for x in v));z=[int(x*c) for x in v];g=math.gcd(*z)
    z=[x//g for x in z]
    return tuple(z if next(x for x in z if x)>0 else [-x for x in z])
def transpose(T,ax,M,dc):
    U={}
    for g in product(*(range(d) for d in dc)):
        z=list(g);v=0
        for i in range(dc[ax]):
            z[ax]=i
            v+=M[g[ax],i]*T[tuple(z)]
        U[g]=v
    return U
def invchart(a):
    d=len(a);P=Matrix.eye(d);v=Matrix(a)
    for i in range(1,d):
        A,B=int(v[0]),int(v[i])
        if not B:continue
        x,y,g=map(int,sp.gcdex(A,B))
        assert x*A+y*B==g and g>0
        T=Matrix.eye(d)
        T[0,0]=x;T[0,i]=y;T[i,0]=-B//g;T[i,i]=A//g
        P=T*P;v=T*v
    if v[0]==-1:
        P[0,:]=-P[0,:];v[0]=1
    assert P*Matrix(a)==Matrix.eye(d)[:,0]
    assert abs(P.det())==1
    return P.inv(),P
def rr(M,p=None):
    if p is None:return M.rank()
    from flint import nmod_mat
    return nmod_mat(M.rows,M.cols,[int(t)%p for t in M],p).rank()
def basis_smith(M):
    q,b,c=smith(M.tolist());B=Matrix(b).T;L=sp.diag(*q)*Matrix(c).T
    # orientation checked independently below; transposition is representation-dependent
    if B*L!=M:
        B=Matrix(b).T;L=sp.diag(*q)*Matrix(c)
    assert B*L==M,(M,q,b,c)
    return B,L

def main():
    H,AA,nnz=pull()
    m=H['chart_dims'];I=H['support']
    ids=[p[0] for p in H['basis_coordinates']]
    A=[[project(v,idx) for v,idx in zip(t,ids)] for t in AA]
    terms=list(product(*(range(d) for d in m)))
    tensor=[]
    for T in A:
        tensor.append([T[0][a]*T[1][b]*T[2][c] for a,b,c in terms])
    s0=2*(u-one)
    # Reparametrize with s=1+t/2 at zero, and s^{-1} at infinity (u now local eps).
    O=[]
    for label,t0,q in [('zero',Q(-2),2*(u-one)),('infty',None,2*(one/u-one))]:
        G=defaultdict(list);v0={};E={}
        for i,T,F in zip(I,A,tensor):
            v,U=regularize(T,t0)
            assert v in (0,-1)
            key=tuple(normline(U[k]) for k in (0,2)) if v<0 else ('regular',i)
            G[key].append(i);v0[i]=v
            R=[];V=[]
            for g in F:
                if not g:R.append(0);V.append(0);continue
                h=u*ff(g.as_expr().subs(sp.Symbol('u'),q.as_expr()))
                # The declared order bound gives a polynomial after shifting.
                assert h.denom.evaluate(0,0)
                c0=h.numer.evaluate(0,0)/h.denom.evaluate(0,0)
                c1=(h.numer.diff(0).evaluate(0,0)-c0*h.denom.diff(0).evaluate(0,0))/h.denom.evaluate(0,0)
                R.append(Q(str(c0)));V.append(Q(str(c1)))
            E[i]=(R,V)
        O0=[]
        for key,L in G.items():
            R=[sum(E[i][0][j] for i in L) for j in range(len(terms))]
            assert not any(R)
            V=[3*sum(E[i][1][j] for i in L) for j in range(len(terms))]
            assert all(q.denominator==1 for q in V)
            if key[0]=='regular':
                cnt=sum(bool(v) for v in V)
                print(label,L,'regular, coefficient gcd',math.gcd(*(int(v) for v in V)),flush=True)
                O0.append(dict(ids=L,regular=True,scaled_constant_tensor=list(map(int,V))))
                continue
            a,c=key;A0,Ax=invchart(a);C0,Cx=invchart(c)
            S=transpose(transpose(dict(zip(terms,V)),0,Ax,m),2,Cx,m)
            assert all(not S[i,j,k] for i,j,k in terms if i and k)
            U=Matrix([[S[0,j,k] for k in range(1,m[2])] for j in range(m[1])])
            W=Matrix([[S[i,j,0] for j in range(m[1])] for i in range(1,m[0])])
            h=Matrix([S[0,j,0] for j in range(m[1])])
            # Only the corner is assignable; explore integer splits and exact minimal ranks.
            candidates=[Matrix.zeros(m[1],1),h]
            UM=U.columnspace();WM=W.T.columnspace()
            M=Matrix.hstack(*UM,*WM) if UM or WM else Matrix.zeros(m[1],0)
            try:
                uv,params=M.gauss_jordan_solve(h)
                uv=uv.subs({v:0 for v in params})
                xx=sum((w*q for w,q in zip(UM,uv[:len(UM),0])),Matrix.zeros(m[1],1))
                if all(t.q==1 for t in xx):candidates.append(xx)
            except ValueError:pass
            D={}
            for x1 in candidates:
                P1=Matrix.hstack(x1,U)
                P2=Matrix.vstack((h-x1).T,W)
                r=rr(P1)+rr(P2);r3=rr(P1,3)+rr(P2,3)
                D[str(tuple(x1))]=dict(rank=r,dirty=r3,U=[list(map(int,f)) for f in P1.tolist()],V=[list(map(int,f)) for f in P2.tolist()])
            row=dict(ids=L,regular=False,off_ranks=[rr(U),rr(W)],off_mod3=[rr(U,3),rr(W,3)],
                     corner=list(map(int,h)),candidates=D,A_basis=A0.tolist(),C_basis=C0.tolist(),scaled_constant_tensor=list(map(int,V)))
            print(label,L,{k:v for k,v in row.items() if k not in ('candidates','A_basis','C_basis','scaled_constant_tensor')},[(x['rank'],x['dirty']) for x in D.values()],flush=True)
            O0.append(row)
        O.append(dict(chamber=label,groups=O0))
    Path('packet_313_dirty_nonflip_pole_packets_result.json').write_text(json.dumps(O,indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':main()
