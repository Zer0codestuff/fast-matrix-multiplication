"""Independent exact replay for the valid 3 + 3 + 14 lower bound on the width21 core."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp

def cp(S):
    U=co.defaultdict(lambda:sp.Integer(0))
    for F in S:
        for t in it.product(*(tuple(i for i,v in enumerate(W)if v)for W in F)):
            z=sp.prod(F[h][t[h]]for h in range(3))
            if z:U[t]+=z
    return {t:z for t,z in U.items()if z}
def apply(T,M):
    Y=T
    for h,A in enumerate(M):
        D={j:[(i,A[i,j])for i in range(A.rows)if A[i,j]]for j in range(A.cols)}
        Z=co.defaultdict(lambda:sp.Integer(0))
        for t,z in Y.items():
            for i,v in D[t[h]]:Z[(*t[:h],i,*t[h+1:])]+=z*v
        Y={t:z for t,z in Z.items()if z}
    return Y
def marginal(T,h):
    N=co.defaultdict(lambda:sp.zeros(36,1))
    for t,v in T.items():N[(*t[:h],*t[h+1:])][t[h]]=v
    return sp.Matrix.hstack(*N.values()).columnspace()
def clean_check(T,V,d,axes):
    for h,F in zip(axes,V):
        a,b=(h+1)%3,(h+2)%3;N=sp.MutableSparseMatrix(d[a],d[b],{})
        for t,z in T.items():N[t[a],t[b]]+=z*F[h][t[h]]
        assert N==F[a]*F[b].T and N.rank()==1
        for g,G in zip(axes,V):
            if g!=h:assert not F[h].dot(G[h])
def main():
 H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text())
 X={tuple(t):sp.Rational(v)for t,v in H['core_physical']}
 U=[[{i:sp.Rational(v)for i,v in W}for W in F]for F in H['formula']]
 U=[[sp.Matrix([V.get(i,0)for i in range(36)])for V in F]for F in U]
 from fmm_a1237_portal_native_shears import evaluation,A as chart
 S=evaluation(chart['base']);D=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text())
 Tstock=cp([[sp.Matrix([sp.Rational(W.get(i,0))for i in range(36)])for W in S[j]]for j in D['large']])
 T=X.copy()
 for t,z in cp(U).items():T[t]=T.get(t,0)+z
 T={t:z for t,z in T.items()if z}
 assert T==Tstock
 # Order the complementary coordinates (p,q,r,s).
 p,q,r=U[3];s=U[6][0];L=U[0][2]
 assert U[3]==[p,q,r] and U[4]==[r,p,q] and U[5]==[q,r,p] and U[6]==[s,s,s]
 R=p+s;v=s-r
 assert U[0]==[R,-v,L] and U[1]==[-v,L,R] and U[2]==[L,R,-v]
 B=[];left=[]
 for h in range(3):
    A=sp.Matrix.hstack(*marginal(X,h));assert A.cols==9
    z,par=A.gauss_jordan_solve(L);assert not par and any(z)
    M=A.row_join(sp.Matrix.hstack(p,q,r,s));J=list(M.T.rref()[1]);assert len(J)==13
    N=M[J,:].inv();G=sp.zeros(13,36)
    for i,k in enumerate(J):G[:,k]=N[:,i]
    assert G*M==sp.eye(13);B.append(M);left.append(G)
 V=apply(T,left);C=apply(X,left);U13=[[left[h]*A[h]for h in range(3)]for A in U]
 assert all(all(i<9 for i in t)for t in C)
 unit=lambda n,i:sp.eye(n)[:,i]
 E=[]
 for i,h in zip((3,4,5),(1,2,0)):
    W=U13[i].copy();W[h]=unit(13,10);E.append(W)
 clean_check(V,E,[13]*3,[1,2,0])
 # After forcing the (p,r) pairs, remove q and r simultaneously: every nuisance contains fixed r.
 J=list(range(10))+[12];P=[sp.eye(13)[J,:]for _ in range(3)]
 for h,F in zip((1,2,0),E):
    assert any(not any(P[g]*F[g])for g in range(3)if g!=h)
 Z=apply(V,P);C1=apply(C,P)
 assert Z==apply({t:z for t,z in T.items()},[P[h]*left[h]for h in range(3)])
 # Now R:=p+s, and p-dual extracts three exact (s,L) pins, independently by cyclic orientation.
 F1=[]
 for i,h in zip((0,1,2),(0,2,1)):
    W=[P[g]*U13[i][g]for g in range(3)];assert W[h]==unit(11,9)+unit(11,10)
    W[h]=unit(11,9);F1.append(W)
 clean_check(Z,F1,[11]*3,[0,2,1])
 Q=[sp.eye(11)[:9,:]for _ in range(3)]
 for h,F in zip((0,2,1),F1):
    assert any(not any(Q[g]*F[g])for g in range(3)if g!=h)
 assert apply(Z,Q)==apply(C1,Q) and len(apply(C1,Q))==len(C)
 Y=dict(terms=21,guaranteed_rank_lower=20,three_q_pins=True,three_R_pins=True,final_core_rank=14,
        normal_form='core plus s-cube and three (s,L)-pair free terms',
        stage_dimensions=[13,11,9],physical_stock_match=True,
        core_reference='FMM-A1432-independent-affine-wire-equivalence-result.json')
 with Path('FMM-A1463-two-round-clean-pin-bound-twenty-result.json').open('x')as file:json.dump(Y,file,indent=2)
 print(Y,flush=True)
if __name__=='__main__':main()
