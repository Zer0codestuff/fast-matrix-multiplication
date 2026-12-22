"""Exact aligned fixed pencils when an opposite marginal is deficient; verify six wired edges."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1386_central_cycle_box_cover_all_marginals_full import setup
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text())
 R=next(r for r in J['classes']if r['absent']==-1)
 E=[{h:sp.Matrix(S[h][i][0])for h,i in W}for W in J['edges']]
 L=[sp.Matrix([[sp.Rational(z)for z in row]for row in W['space']])for W in R['spaces']]
 V,D=setup();x=sp.symbols('x:3');C=[];W0=[]
 for h in range(3):
    W=project(T,h,V[h]);b,c=(h+1)%3,(h+2)%3
    M=[sp.Matrix(9,9,lambda i,j:W.get(tuple({h:a,b:i,c:j}[v]for v in range(3)),0))for a in range(3)]
    Z=[A[b]*A[c].T for A in E if h not in A];G=[]
    for g in (b,c):
        f=lambda U:L[g]*U if g==b else U*L[g].T
        L0=sp.Matrix.hstack(*(sp.Matrix(list(f(U)))for U in Z));assert L0.rank()==2
        B=[]
        for A in M:
            v,w=L0.gauss_jordan_solve(sp.Matrix(list(f(A))));assert not w
            C0=A-sum((z*B for z,B in zip(v,Z)),sp.zeros(9));assert not any(f(C0))
            B.append(C0)
        G.append(B)
        assert sp.Matrix.vstack(*B).rank()==sp.Matrix.hstack(*B).rank()==6
        assert [A.rank()for A in B]==[2,2,2]

        X=sum((u*A for u,A in zip(x,B)),sp.zeros(9))
        Q=X.subs(dict(zip(x,[sp.Integer(2),sp.Integer(3),sp.Integer(5)])))
        I=list(Q.T.rref()[1]);J0=list(Q[I,:].rref()[1]);assert len(I)==len(J0)==6
        p=sp.factor(X.extract(I,J0).det());q=sp.factor(p/(x[0]*x[1]*x[2])**2)
        assert q.is_Rational and q
        print(h,g,p,flush=True)
        C.append(dict(mode=h,opposite_deficit=g,rows=I,cols=J0,det=str(p)))
    assert G[0]==G[1]
    W0.append(G[0])
 # Check the wired directions for every choice of deficient pair.
 F=[]
 for (a,b),Z in D.items():
    c=3-a-b;w={ij:tuple(f.dot(A)for f in V[c])for ij,A in Z.items()}
    roots=sorted((ij,v)for ij,v in w.items()if sum(x!=0 for x in v)>1)
    assert len(roots)==2
    assert roots[0][0][0]!=roots[1][0][0] and roots[0][0][1]!=roots[1][0][1]
    q=[tuple(1 if i==j else 0 for i in range(3))for j in range(3)]
    mixed=[v for i,v in roots];zero=q[0]
    assert sp.Matrix([zero,*mixed]).det()
    assert sum(v==q[1]or v==tuple(-a for a in q[1])for v in w.values())==2
    assert sum(v==q[2]or v==tuple(-a for a in q[2])for v in w.values())==2
    F.append(dict(pair=[a,b],mixed=[[ij,list(map(str,v))]for ij,v in roots],wire=[[ij,list(map(str,v))]for ij,v in sorted(w.items())]))
 print('mixed rows/columns:',[r['mixed']for r in F],flush=True)
 with Path('FMM-A1397-fixed-pencil-rank-two-slices-result.json').open('x')as file:
    json.dump(dict(pencils=C,wires=F),file,indent=2);file.write('\n')
if __name__=='__main__':main()
