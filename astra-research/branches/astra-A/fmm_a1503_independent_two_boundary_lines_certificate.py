"""Recompute exact constant witnesses for the general two-line side-perturbation theorem."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1499_protected_pencil_cross_block_cuts import affine,native_blocks

def contract(T,g,q):
    a,b=(g+1)%3,(g+2)%3
    A=sp.zeros(6)
    for t,v in T.items():A[t[a],t[b]]+=v*q[t[g]]
    return A.applyfunc(sp.expand)
def projected_columns(T,h,Q,R):
    """Apply pair projections with independent direct coordinate accumulation."""
    a,b=(h+1)%3,(h+2)%3
    A=sp.zeros(6,len(Q)*len(R))
    for t,v in T.items():
        for i,j in it.product(range(len(Q)),range(len(R))):
            if (c:=Q[i][t[a]]*R[j][t[b]]):
                A[t[h],i*len(R)+j]+=c*v
    return A.applyfunc(sp.expand)
def columns(T,h,P,U=None):
    if U is not None:
        space=[sp.Matrix.hstack(F,U).T.nullspace()for F in P]+[sp.Matrix.hstack(*P,U).T.nullspace(),list(sp.eye(6).columnspace())]
        dual=[sp.Matrix.vstack(F,U).nullspace()for F in P]+[sp.Matrix.vstack(*P,U).nullspace(),list(sp.eye(6).columnspace())]
    else:
        space=[F.T.nullspace()for F in P]+[sp.Matrix.hstack(*P).T.nullspace(),list(sp.eye(6).columnspace())]
        dual=[F.nullspace()for F in P]+[sp.Matrix.vstack(*P).nullspace(),list(sp.eye(6).columnspace())]
    V=sp.Matrix.hstack(*(projected_columns(T,h,space[i],dual[j])for i,j in [(0,1),(1,0),(2,3),(3,2)]))
    return V[:,[i for i in range(V.cols)if any(V[:,i])]]
def sign(t):return (-1)**sum(t[i]>t[j]for i in range(len(t))for j in range(i+1,len(t)))
def minor(A,I,J):
    return sp.expand(sum(sign(p)*sp.prod(A[I[k],J[p[k]]]for k in range(len(I)))for p in it.permutations(range(len(I)))))
def main():
 H=json.loads(Path('FMM-A1501-protected-pencil-exception-branch-result.json').read_text());R=[]
 for side in range(2):
    T,F,B,Z,Y=affine(side);G=[];exc=[];R0=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;P,U,Q,l=native_blocks(T,F,B,h);G.append(P)
        assert P[0].rank()==P[1].rank()==2 and U.rank()==1
        L=sp.Matrix.hstack(*P,U);M=sp.Matrix.vstack(*P,U)
        assert L.rank()==M.rank()==5
        Rside=[]
        for g,q in ((a,L.T.nullspace()[0]),(b,M.nullspace()[0])):
            A=contract(Y,g,q);i,k,v=H[side]['generic_branch'][h]['concision'][len(Rside)]['fixed'][0]
            assert A[i,k]==sp.Rational(v)!=0
            Rside.append([g,i,k,v])
        exc.extend(sp.expand(sum(Z[6*h+k]*q[k]for k in range(6))-v)for q,v in zip(Q,l))
        A=columns(Y,h,P,U);w=None
        for I,J in it.product(it.combinations(range(A.rows),2),it.combinations(range(A.cols),2)):
            q=minor(A,I,J)
            if q and not q.free_symbols:w=[I,J,str(q)];break
        assert w is not None
        R0.append(dict(axis=h,full_margins=Rside,rank2_minor=w))
    E,b0=sp.linear_eq_to_matrix(exc,Z);W,p=E.gauss_jordan_solve(b0);A0=dict(zip(Z,W))
    Y={t:q for t,v in Y.items()if (q:=sp.expand(v.subs(A0,simultaneous=True)))}
    h=0;a,b=(h+1)%3,(h+2)%3;P=G[h]
    M=[];E0=H[side]['exception_branch'][h]
    for g,N,c0 in zip((a,b),(sp.Matrix.hstack(*P),sp.Matrix.vstack(*P).T),E0['concision']):
        Q=N.T.nullspace();V=[contract(Y,g,q)for q in Q];A=sp.Matrix.hstack(*(sp.Matrix(list(V0))for V0 in V))
        I,v=c0['witness'][0];assert minor(A,I,[0,1])==sp.Rational(v)!=0
        M.append([g,I,v])
    A=columns(Y,h,P);U=E0['cut'][0]
    # Original certificate records uncompressed column indices; redo the search independently.
    q0=None
    for I,J in it.product(it.combinations(range(6),3),it.combinations(range(A.cols),3)):
        q=minor(A,I,J)
        if q and not q.free_symbols:q0=[I,J,str(q)];break
    assert q0 is not None
    R.append(dict(side=side,generic=R0,all_exception=dict(axis=0,full_margins=M,rank3_minor=q0),rank_lower=10))
    print(R[-1],flush=True)
 with Path('FMM-A1503-independent-two-boundary-lines-certificate-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
