"""Constrained exact 4×8×8 lifts of a rotated Strassen seven-product middle block."""
from pathlib import Path
import itertools as it,json,collections as co,random
import sympy as sp
from fmm_a1361_strassen_flag_lift_context import context
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
from fractions import Fraction as Q

def flat(A):return {j:Q(v)for j,v in enumerate(A)if v}
def standard():
 # Input 2×2 row-major X,V, output same layout.
 U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
 V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
 W=[[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
 return [[sp.Matrix(2,2,f)for f in row]for row in zip(U,V,W)]
def scheme(T,P,Q,R):
 L=[]
 for U,V,W in standard():
    a=sp.Matrix([sum(U[i,j]*B[i,j]for i,j in it.product(range(2),repeat=2))for B in T])
    u=sp.Matrix(list(W.T));v=sp.Matrix(list(V.T))
    L.append((a,u,v))
 return L
def middle(F,P,Q,R):
 Fi=[P*B*Q.inv()for B in F]
 raw=scheme(Fi,P,Q,R);Z=[]
 for (a,u,v) in raw:
    W=u.reshape(2,2).T # convert copy-major to row-major layout
    V=v.reshape(2,2).T
    # output transforms as P^{-1} O R; right functional precomposes Y->QYR^{-1}
    W=P.inv()*W*R;V=Q.T*V*R.inv().T
    Z.append((a,sp.Matrix(list(W.T)),sp.Matrix(list(V.T))))
 assert all(sp.diag(A,A)==sum((a[i]*u*v.T for a,u,v in Z),sp.zeros(4))for i,A in enumerate(F))
 return Z
def simple_solver(M,L,side):
 R=[]
 for j in range(2):
    if side==0:
        q=sp.Matrix([V[j,j]for V in M]);N=sp.Matrix([[V[j,k]for k in range(2,6)]for V in M])
        F=[outer(flat(a),flat(v))for a,u,v in L]
    else:
        q=sp.Matrix([V[6+j,6+j]for V in M]);N=sp.Matrix([[V[k,6+j]for k in range(2,6)]for V in M])
        F=[outer(flat(a),flat(u))for a,u,v in L]
    B=[*F,*(outer(flat(q),{k:Q(1)})for k in range(4))]
    Z={36*i+j0:Q(N[i,j0])for i,j0 in it.product(range(4),repeat=2)if N[i,j0]}
    if coordinate_target(B,Z) is None:return
    C=sp.Matrix([[b.get(36*i+k,0)for b in B]for i,k in it.product(range(4),repeat=2)])
    y,par=C.gauss_jordan_solve(sp.Matrix(list(N)))
    ns=[sp.Symbol(f'p{side}{j}{i}')for i in range(len(par))]
    R.append((q,list(y.subs(dict(zip(par,ns)))),ns))
 return R
def solve_tail(Z,A,B,L):
 E=[];v=[p for q,l,S in [*A,*B]for p in S]
 for j,k in it.product(range(2),repeat=2):
    T=sp.Matrix([X[j,6+k]for X in Z])-sum((a*A[j][1][i]*B[k][1][i]for i,(a,u,w)in enumerate(L)),sp.zeros(4,1))
    C=sp.Matrix.hstack(A[j][0],B[k][0]); N=C.T.nullspace()
    E.extend(sp.expand((z.T*T)[0])for z in N)
 P=[z for z in E if z]
 if not v:
    return [{}]if not P else []
 if not P:return [dict.fromkeys(v,0)]
 D=sp.groebner(P,*v,domain=sp.QQ,order='grevlex')
 if D.exprs==[1]:return []
 try:
    R=sp.solve(D.exprs,v,dict=True,simplify=False)
 except (NotImplementedError,ValueError):return []
 for W in R:
    Q0=dict.fromkeys(set(v)-W.keys(),0);Q0.update({a:b.subs(Q0)for a,b in W.items()})
    if all(z.is_Rational for z in Q0.values()) and all(z.subs(Q0)==0 for z in P):
        return [Q0]
 return []
def write(idx,pqs,Z,M,W,G,L,A,B,F):
 J=[]
 for i,(a,u,v) in enumerate(L):
    u0=sp.Matrix([*[A[j][1][i].subs(F)for j in range(2)],*list(u),0,0])
    v0=sp.Matrix([0,0,*list(v),*[B[j][1][i].subs(F)for j in range(2)]])
    J.append((a,u0,v0))
 T=[]
 for j,k in it.product(range(2),repeat=2):
    y=sp.Matrix([X[j,6+k]for X in Z])-sum((a*u[j]*v[6+k]for a,u,v in J),sp.zeros(4,1))
    z,p=sp.Matrix.hstack(A[j][0],B[k][0]).gauss_jordan_solve(y)
    assert not p
    T.append(list(z))
 for j in range(2):
    a,l,_=A[j];u=sp.eye(8)[:,j]
    v=sp.Matrix([int(k==j)for k in range(2)]+[z.subs(F)for z in l[7:]]+[T[2*j+k][0]for k in range(2)])
    J.append((a,u,v))
 for k in range(2):
    a,l,_=B[k];u=sp.Matrix([T[2*j+k][1]for j in range(2)]+[z.subs(F)for z in l[7:]]+[int(k==j)for j in range(2)])
    v=sp.eye(8)[:,6+k];J.append((a,u,v))
 F0=[(a,G*u,W.T*G.inv().T*v)for a,u,v in J]
 assert all(X==sum((a[i]*u*v.T for a,u,v in F0),sp.zeros(8))for i,X in enumerate(M))
 with Path(f'FMM-A1362-width11-exact-compact-{idx}.json').open('x')as file:
    json.dump(dict(idx=idx,pqs=[list(map(str,k))for k in pqs],terms=[[list(map(str,x))for x in q]for q in F0]),file)
def choices():
 D=[]
 for a in it.product(range(-1,2),repeat=4):
    if a[0]*a[3]-a[1]*a[2]==0:continue
    z=next(i for i in a if i)
    if z<0:continue
    D.append(sp.Matrix(2,2,a))
 D.sort(key=lambda A:(A!=sp.eye(2),sum(bool(v)for v in A),tuple(A)))
 rr=random.Random(1362); H=co.OrderedDict()
 I=sp.eye(2)
 for A in D:
    for m in range(3):
        F=[I,I,I];F[m]=A;H[tuple(tuple(z)for z in F)]=F
 for n in range(800):
    F=rr.choices(D,k=3);H[tuple(tuple(z)for z in F)]=F
 return H.values()
def main():
 for idx in (3,12):
    Z,M,W,G,F,D=context(idx);C=co.Counter()
    for P,Q,R in choices():
        L=middle(F,P,Q,R)
        A=simple_solver(Z,L,0);B=simple_solver(Z,L,1)
        C['L',bool(A),'R',bool(B)]+=1
        if A is not None and B is not None:
            C['joint']+=1
            X=solve_tail(Z,A,B,L)
            if X:
                write(idx,(P,Q,R),Z,M,W,G,L,A,B,X[0]);print('FOUND',idx,flush=True);return
    print(idx,C,flush=True)
 with Path('FMM-A1362-strassen-flag-lift-search-result.json').open('x')as file:
    json.dump(dict(found=False,counts=[[list(k)if isinstance(k,tuple)else k,v]for k,v in C.items()]),file)
if __name__=='__main__':main()
