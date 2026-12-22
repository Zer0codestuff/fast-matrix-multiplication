"""Finite projective ratio cones for a hypothetical rank14 completion (δ successor nonzero)."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact

def main():
    H=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
    T=exact();T.pop((9,9,9));R=[]
    for O in H:
        h=O['axis'];a,b=(h+1)%3,(h+2)%3;Q=O['source'];rows,cols=O['rows'],O['cols']
        M=[sp.Matrix(9,9,lambda i,j:T.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(9)]
        N=sum((x*M[i]for i,x in enumerate(Q['reference'])),sp.zeros(9));B=sp.Matrix(O['flags_basis']).applyfunc(sp.Rational)
        Y=[B.inv()*M0*N.inv()*B for M0 in M];Z=Y[:-1];E=Y[-1]
        P={tuple(p)for p in O['support_offdiag']}
        G=[g for g in it.permutations(cols)if all((i,j)in P for i,j in zip(rows,g))]
        assert len(G)==1
        edges=list(zip(rows,G[0]))
        assert all(not any((i,k)in P and (k,j)in P for k in range(9))for i,j in edges)
        corner=[(i,j,str(E[i,j]))for i in range(9)if i not in rows for j in range(9)if j not in cols and E[i,j]]
        assert corner
        L=sp.eye(9)[:,8]
        corner=[(i,j,z)for i,j,z in corner if not (B.inv()*L)[i] and not (L.T*N.inv()*B)[j]]
        assert corner
        i,j,_=corner[0];rows0=[k for k in range(9)if k not in rows and k!=i];cols0=[k for k in range(9)if k not in cols and k!=j]
        assert len(rows0)==len(cols0)==2
        C=[sp.Matrix([[W[i,i]for W in Z]])for i in range(9)]
        Q0=[]
        def norm(F):
            W,K=sp.Matrix.vstack(*F).rref();return W[:len(K),:]
        for u,v in [(i,j),tuple(rows0),tuple(cols0)]:
            W=norm([C[u],C[v]]);assert W.rows==2
            Q0.append((W,('pair',u,v)))
        for u in range(9):
            Q0.append((C[u],('nonzero',u)))
        for i,j in edges:
            W=norm([C[i],C[j],sp.Matrix([[W[i,j]for W in Z]])]);assert W.rows==3
            Q0.append((W,('cover',i,j)))
        P0={}
        for A,ref in Q0:
            s=tuple(map(str,A))
            P0.setdefault(s,(A,[]))[1].append(ref)
        F=[]
        for W,K in P0.values():
            if any(Z.rows>W.rows and Z.col_join(W).rank()==Z.rows for Z,_ in P0.values()):continue
            F.append(dict(rows=[[str(v)for v in r]for r in W.tolist()],references=K))
        Q1=dict(axis=h,native_corner=corner,matched_edges=edges,remaining_rows=rows0,remaining_cols=cols0,maximal_exceptional_spaces=F)
        print(h,'corner',corner,'edges',edges,'maximal',len(F),[sum(len(X['rows'])==i for X in F)for i in (2,3)],flush=True)
        R.append(Q1)
    with Path('FMM-A1552-all-exterior-parameters-sharp-ratio-cones-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
