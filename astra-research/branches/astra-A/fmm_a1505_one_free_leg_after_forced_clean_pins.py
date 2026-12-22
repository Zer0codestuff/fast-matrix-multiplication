"""One-free-leg perturbation: repeat invisible-slot proof with the two surviving protected pencils."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1484_two_bridge_after_protected_pins import make
from fmm_a1499_protected_pencil_cross_block_cuts import native_blocks
from fmm_a1503_independent_two_boundary_lines_certificate import columns,contract,minor
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices

def run(side,free):
    T,F,B=make(side);Z=sp.symbols('z:24');Y=T.copy();N=[]
    for h,A in F:
        for i in range(6):N.append([A[g]if g!=h else sp.eye(6)[:,i]for g in range(3)])
    for i in range(6):N.append([B[g][0]if g!=free else sp.eye(6)[:,i]for g in range(3)])
    assert len(N)==24
    for v,U in zip(Z,N):
        for t in it.product(*(range(6)for _ in range(3))):
            if all(U[h][t[h]]for h in range(3)):Y[t]=Y.get(t,0)+v*sp.prod(U[h][t[h]]for h in range(3))
    exc=[];states=[];R=[]
    for h in range(3):
        if h==free:continue
        P,U,Q,l=native_blocks(T,F,B,h);states.append((h,P))
        a,b=(h+1)%3,(h+2)%3;L=sp.Matrix.hstack(*P,U);M=sp.Matrix.vstack(*P,U)
        C=[]
        for g,q in ((a,L.T.nullspace()[0]),(b,M.nullspace()[0])):
            A=contract(Y,g,q)
            C.append([(a,b,str(v))for a,b in it.product(range(6),repeat=2)if (v:=A[a,b])and not v.free_symbols])
        A=columns(Y,h,P,U);w=None
        for I,J in it.product(it.combinations(range(A.rows),2),it.combinations(range(A.cols),2)):
            q=minor(A,I,J)
            if q and not q.free_symbols:w=[I,J,str(q)];break
        print(side,free,'held',h,'nonexception concision',[bool(x)for x in C],'rank2',w,flush=True)
        s=[sp.expand(sum(Z[6*h+k]*q[k]for k in range(6))-v)for q,v in zip(Q,l)]
        if all(C)and w is not None:exc.extend(s)
        R.append(dict(axis=h,concision=C,rank2=w,exception=[str(q)for q in s],forced=all(C)and w is not None))
    E,b0=sp.linear_eq_to_matrix(exc,Z);W,p=E.gauss_jordan_solve(b0);A0=dict(zip(Z,W))
    Y={t:q for t,v in Y.items()if (q:=sp.expand(v.subs(A0,simultaneous=True)))}
    K=[]
    for h,P in states:
        if not next(Q['forced']for Q in R if Q['axis']==h):continue
        a,b=(h+1)%3,(h+2)%3
        M=[]
        for g,N in ((a,sp.Matrix.hstack(*P)),(b,sp.Matrix.vstack(*P).T)):
            Q=N.T.nullspace();V=[contract(Y,g,q)for q in Q];A=sp.Matrix.hstack(*(sp.Matrix(list(V0))for V0 in V))
            w=None
            for I in it.combinations(range(36),2):
                v=minor(A,I,[0,1])
                if v and not v.free_symbols:w=[I,str(v)];break
            M.append(w)
        A=columns(Y,h,P);q0=None
        for I,J in it.product(it.combinations(range(6),3),it.combinations(range(A.cols),3)):
            q=minor(A,I,J)
            if q and not q.free_symbols:q0=[I,J,str(q)];break
        print(side,free,'exception held',h,'concision',M,'rank3',q0,flush=True)
        K.append(dict(axis=h,concision=M,rank3=q0))
        if all(M)and q0:break
    return dict(side=side,free=free,generic=R,exception=K,closed=any(all(A['concision'])and A['rank3']for A in K))
def main():
 R=[]
 for i,h in it.product(range(2),range(3)):
    R.append(run(i,h))
 with Path('FMM-A1505-one-free-leg-clean-pins-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
