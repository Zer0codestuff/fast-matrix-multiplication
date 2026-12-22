"""Rigorous conditional concision and all-exception reduction for the six-core family."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1499_protected_pencil_cross_block_cuts import affine,native_blocks,matrix
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def main():
 R=[]
 for j in range(2):
    T,F,B,Z,Y=affine(j);exc=[];C=[];states=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;P,U,Q,l=native_blocks(T,F,B,h);states.append((P,U))
        L=sp.Matrix.hstack(*P,U).T.nullspace()[0];R0=sp.Matrix.vstack(*P,U).nullspace()[0]
        M=[]
        for g,q in ((a,L),(b,R0)):
            W=matrices(Y,[6]*3,g);A=sum((v*X for v,X in zip(q,W)),sp.zeros(6))
            S=[(r,k,str(v))for r,k in it.product(range(6),repeat=2)if (v:=A[r,k])and not v.free_symbols]
            M.append(dict(mode=g,alpha=list(map(str,q)),fixed=S))
        X=[sp.expand(sum(Z[6*h+k]*q[k]for k in range(6))-v)for q,v in zip(Q,l)];exc.extend(X)
        C.append(dict(axis=h,concision=M,force_exception=bool(all(q['fixed']for q in M)),condition=list(map(str,X))))
        print(j,h,'conditional fixed entries',[[z for z in A['fixed']]for A in M],flush=True)
    A,b=sp.linear_eq_to_matrix(exc,Z);W,p=A.gauss_jordan_solve(b);coeff=dict(zip(Z,W))
    Y={t:q for t,v in Y.items()if (q:=sp.expand(v.subs(coeff,simultaneous=True)))}
    K=[]
    for h,(P,U) in enumerate(states):
        a,b=(h+1)%3,(h+2)%3;Q1=[];Q2=[]
        for g,L in [(a,sp.Matrix.hstack(*P)),(b,sp.Matrix.vstack(*P).T)]:
            W=matrices(Y,[6]*3,g)
            Q0=L.T.nullspace();V0=[sum((u*A for u,A in zip(q,W)),sp.zeros(6))for q in Q0]
            N=sp.Matrix.hstack(*(sp.Matrix(list(V))for V in V0));fixed=[]
            for I in it.combinations(range(36),2):
                v=sp.expand(N[list(I),:].det())
                if v and not v.free_symbols:fixed.append([I,str(v)]);break
            Q1.append(dict(mode=g,witness=fixed))
        # Concise branch: two invisible slots; remove every active rank-two block.
        # The unknown rank-one U no longer appears in this protected pencil.
        for i,k in ((0,1),(1,0),(2,3),(3,2)):
            L=(P[i].T if i<2 else sp.Matrix.hstack(*P).T).nullspace()if i!=3 else list(sp.eye(6).columnspace())
            R0=(P[k] if k<2 else sp.Matrix.vstack(*P)).nullspace()if k!=3 else list(sp.eye(6).columnspace())
            A=project(project(Y,a,L),b,R0);d=[6]*3;d[a]=len(L);d[b]=len(R0);Q2.append(matrix(A,d,h))
        A=sp.Matrix.hstack(*Q2);idx0=[j0 for j0 in range(A.cols)if any(A[:,j0])];A=A[:,idx0]
        crit=[]
        for I,J in it.product(it.combinations(range(6),3),it.combinations(range(A.cols),3)):
            q=sp.expand(A.extract(I,J).det())
            if q and not q.free_symbols:crit.append(dict(rows=I,col=[idx0[k]for k in J],minor=str(q)));break
        print(j,h,'all-exception concision',Q1,'constant rank3 cut',crit,flush=True)
        K.append(dict(axis=h,concision=Q1,cut=crit))
    R.append(dict(side=j,generic_branch=C,exception_params=list(map(str,p)),exception_branch=K))
 with Path('FMM-A1501-protected-pencil-exception-branch-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
