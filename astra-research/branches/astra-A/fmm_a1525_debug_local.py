"""Global bilinear constraints for inner-only completion via torus and restricted Koszul minors."""
import itertools as it,json,random,collections as co
from pathlib import Path
import sympy as sp
from fmm_a1521_masked_rank14_completion_search import setup

def wedge(u):
    return sp.Matrix(3,3,lambda i,j: [u[a] if j==b else -u[b] if j==a else 0 for a,b in [(0,1),(0,2),(1,2)]][i])
def pureK(u,v,w):
    return sp.kronecker_product(wedge(u),w*v.T)
def inp(B):
    K=sp.zeros(30)
    for i,j in enumerate(((0,1),(0,2),(1,2))):
        a,b=j;K[10*i:10*i+10,10*a:10*a+10]=-B[b].T
        K[10*i:10*i+10,10*b:10*b+10]=B[a].T
    return K

def main():
    _,V,_=setup();T={p:sp.Rational(V[p])for p in it.product(range(10),repeat=3)if V[p]};assert all(z.q==1 for z in T.values())
    P=sp.symbols('w:27');W=[sp.Matrix([*P[9*h:9*h+9],0])for h in range(3)]
    sources=sp.eye(10);L=sources[:,8];s=sources[:,9];D=[]
    J=json.loads(Path('FMM-A1524-completion-commutator-tangent-equations-result.json').read_text())
    for z,R in enumerate(J[:1]):
        h=R['axis'];a,b=(h+1)%3,(h+2)%3
        F=sp.Matrix([R[v]for v in ('ref','u','v')])
        M=[sp.zeros(10)for _ in range(3)]
        for t,v in T.items():
            for i,f in enumerate(F[:,t[h]]):
                if f:M[i][t[a],t[b]]+=v*f
        A=inp(M);assert A.rank()==27
        Q=sp.Matrix.hstack(*A.nullspace());D0=sp.Matrix.hstack(*A.T.nullspace()).T
        pert=[pureK(F*W[h],s,L),pureK(F*L,W[a],s),pureK(F*s,L,W[b])]
        # Check orientation independently against contraction-entry assembly.
        for j in range(3):
            u,v,w=[(F*W[h],s,L),(F*L,W[a],s),(F*s,L,W[b])][j]
            assert pert[j]==inp([u[i]*v*w.T for i in range(3)])
        X=sp.Matrix.hstack(*(sp.kronecker_product(v,s)for v in wedge(F*L).columnspace()))
        Y=sp.Matrix.hstack(*(sp.kronecker_product(v,L)for v in wedge(F*s).T.columnspace()))
        assert X.cols==Y.cols==2
        # A basis of admissible rational deletion lines suffices for a certificate.
        for side,B0,i in [(0,X,1),(1,Y,2)]:
            for p in (B0[:,0],B0[:,1],B0[:,0]+B0[:,1]):
                E=D0 if side else sp.Matrix.hstack(*A.row_join(p).T.nullspace()).T
                G=Q if not side else sp.Matrix.hstack(*(A.col_join(p.T)).nullspace())
                if z < 1: print('dims',side,E.rows,G.cols,flush=True)
                if (E.rows,G.cols)!=(2,3) and (E.rows,G.cols)!=(3,2):continue
                N=[(E*C*G).applyfunc(sp.expand) for C in pert]; print('N',N)
                for j in range(3):
                    if i==j:continue
                    Z=co.Counter()
                    for r,c in it.product(it.combinations(range(E.rows),2),it.combinations(range(G.cols),2)):
                        q=N[i].extract(r,c);p1=N[j].extract(r,c)
                        f=sp.Poly((q+p1).det()-q.det()-p1.det(),*P,domain=sp.QQ)
                        if f:
                            g=sp.factor(f.monic().as_expr())
                            Z[str(g)]+=1
                    if Z:D.append(dict(record=z,axis=h,side=side,protected=i,other=j,equations=list(Z)))
        print('record',z,'eq batches',len(D),flush=True)
    with Path('FMM-A1525-debug-torus-local-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
