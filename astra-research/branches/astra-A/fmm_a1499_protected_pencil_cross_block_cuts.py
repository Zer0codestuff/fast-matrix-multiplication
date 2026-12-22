"""Known 2+2 pencil blocks leave rank-one cross blocks at a rank-six point."""
from pathlib import Path
import itertools as it,json,collections as co,random
import sympy as sp
from fmm_a1484_two_bridge_after_protected_pins import make
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def affine(side):
 T,F,B=make(side);Z=sp.symbols('z:26');Y=T.copy();N=[]
 for h,A in F:
    for i in range(6):N.append([A[g]if g!=h else sp.eye(6)[:,i]for g in range(3)])
 N.extend(it.product(*B));assert len(N)==26
 for v,U in zip(Z,N):
    for t in it.product(*(range(6)for _ in range(3))):
        if all(U[h][t[h]]for h in range(3)):Y[t]=Y.get(t,0)+v*sp.prod(U[h][t[h]]for h in range(3))
 return T,F,B,Z,Y

def native_blocks(T,F,B,h):
 a,b=(h+1)%3,(h+2)%3;W=sp.Matrix.hstack(*B[h],*(A[h]for g,A in F if h in A));Q=W.T.nullspace();V=matrices(T,[6]*3,h)
 D=[sum((u*V[k]for k,u in enumerate(q)),sp.zeros(6))for q in Q];A0=next(A for g,A in F if g==h);U=A0[a]*A0[b].T
 P=[];l=[];z=sp.Symbol('t')
 for N in D:
    A=N+z*U;A0=A.subs(z,2);J=list(A0.rref()[1]);I=list(A0[:,J].T.rref()[1]);assert len(J)==3
    d=sp.Poly(A.extract(I,J).det(),z);assert d.degree()==1;q=-d.nth(0)/d.nth(1)
    A=N+q*U;assert A.rank()==2
    P.append(A);l.append(q)
 assert sp.Matrix.hstack(*P,U).rank()==5 and sp.Matrix.vstack(*P,U).rank()==5
 return P,U,Q,l
def mins(A,r):
    R=[];rr=random.Random(1499)
    rows=list(range(A.rows));cols=list(range(A.cols))
    for I,J in it.product(it.combinations(rows,r),it.combinations(cols,r)):
        q=sp.expand(A.extract(I,J).det(method='berkowitz'))
        if q:R.append(dict(rows=I,cols=J,poly=str(q)))
        if q and not q.free_symbols:return R
    return R
def matrix(Y,d,h):
    a,b=(h+1)%3,(h+2)%3;A=sp.zeros(d[h],d[a]*d[b])
    for t,z in Y.items():A[t[h],d[b]*t[a]+t[b]]=z
    return A
def main():
 R=[]
 for j in range(2):
    T,F,B,Z,Y=affine(j);C=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;P,U,Q,l=native_blocks(T,F,B,h);V=[]
        for i,k in ((0,1),(1,0)):
            A=sp.Matrix.hstack(P[i],U).T.nullspace();B0=sp.Matrix.vstack(P[k],U).nullspace()
            assert len(A)==len(B0)==3
            T0=project(project(Y,a,A),b,B0);d=[3]*3;d[h]=6
            N=[mins(matrix(T0,d,g),2)for g in range(3)]
            M=[mins(matrix(T0,d,g),3) for g in range(3)]
            print(j,h,i,k,'fixed nonzero minors',[[q['poly']for q in L if not sp.sympify(q['poly']).free_symbols]for L in N],
                  'fixed triple',[[q['poly']for q in L if not sp.sympify(q['poly']).free_symbols]for L in M],flush=True)
            V.append(dict(direction=[i,k],rank1_minors=N,rank2_minors=M))
        C.append(dict(axis=h,exceptional=[str(sum(Z[6*h+k]*q[k]for k in range(6))-v)for q,v in zip(Q,l)],projections=V))
    R.append(dict(side=j,pencils=C))
 with Path('FMM-A1499-protected-pencil-cross-block-cuts-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
