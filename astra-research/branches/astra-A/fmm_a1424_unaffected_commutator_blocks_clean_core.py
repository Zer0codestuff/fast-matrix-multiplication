"""Look for robust Schur-quotient commutators in the clean residual pencil."""
from pathlib import Path
import itertools as it,json
import sympy as sp

def setup(idx,h):
 A=next(x for x in json.loads(Path('FMM-A1415-clean-slices-reduce-two-plus-cores-result.json').read_text())if x['idx']==idx)
 d=A['shape'];n=d[h];X={tuple(t):sp.Rational(z)for t,z in A['tensor']};b,c=(h+1)%3,(h+2)%3
 E=[{int(h):sp.Matrix([sp.Rational(z)for z in u])for h,u in P.items()}for P in A['pin_vectors']]
 I=[W for W in E if h not in W]
 Y=[W[b]*W[c].T for W in I]
 U=sp.Matrix.hstack(*(W[b]for W in I));V=sp.Matrix.vstack(*(W[c].T for W in I))
 P0=sp.Matrix.vstack(*(W[h].T for W in E if h in W)).nullspace()
 S=[sp.Matrix(d[b],d[c],lambda i,j:X.get(tuple({h:s,b:i,c:j}[g]for g in range(3)),0))for s in range(n)]
 M=[sum((x*A for x,A in zip(p,S)),sp.zeros(d[b],d[c]))for p in P0]
 return d,M,U,V,Y,P0

def main():
 R=[]
 for idx in (1,4):
  for h in range(3):
    d,M,U,V,Y,P=setup(idx,h);n=M[0].rows;r=len(M);L=[]
    W0=[]
    for q in [[1]*r,[i+1 for i in range(r)],[2**i for i in range(r)],[2**(i*i)for i in range(r)],
              *(list(sp.eye(r)[:,i])for i in range(r))]:
        K=sum((x*A for x,A in zip(q,M)),sp.zeros(n));k=K.rank()
        if k==n:W0.append((q,K))
    print(idx,h,'shape',d,'pencil',r,'inverse refs',len(W0),flush=True)
    for t,K in W0:
        Z=K.inv();B=V*Z*U;D=sp.factor((sp.eye(len(Y))+sp.diag(*sp.symbols('y:'+str(len(Y))))*B).det())
        for i,j in it.combinations(range(r),2):
            A,C=M[i],M[j]
            X=sp.Matrix.hstack(U,A*Z*U,C*Z*U).T.nullspace()
            R0=V.nullspace()
            D0=A*Z*C-C*Z*A
            q=(sp.Matrix.hstack(*X).T*D0*sp.Matrix.hstack(*R0)).rank() if X and R0 else 0
            L0=U.T.nullspace();Y0=sp.Matrix.vstack(V,V*Z*A,V*Z*C).nullspace()
            q1=(sp.Matrix.hstack(*L0).T*D0*sp.Matrix.hstack(*Y0)).rank() if L0 and Y0 else 0
            L.append(dict(reference=t,pair=[i,j],left=q,right=q1,det_factor=str(D),coupling=[[str(v)for v in z]for z in B.tolist()]))
    print('best',max((max(x['left'],x['right'])for x in L),default=0),flush=True)
    R.append(dict(idx=idx,h=h,d=d,records=L))
 with Path('FMM-A1424-unaffected-commutator-blocks-clean-core-result.json').open('x')as file:json.dump(R,file,default=str)
if __name__=='__main__':main()
