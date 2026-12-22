"""Exploit the diagonal pencil property forced by rank six in the cleaned bridge residual."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1484_two_bridge_after_protected_pins import make
from fmm_a1475_shared_cube_uniform_spectral_peeling import matrices
x,y,b,c=sp.symbols('x y a b')
def main():
 R=[]
 for j in range(2):
  T,F,B=make(j);d=[6]*3;print(j,flush=True)
  for h in range(3):
   a0,b0=(h+1)%3,(h+2)%3;W=sp.Matrix.hstack(*B[h],*(A[h]for g,A in F if h in A));Q=W.T.nullspace();V=matrices(T,d,h);N=[sum((u*V[k]for k,u in enumerate(q)),sp.zeros(6))for q in Q];assert len(Q)==2
   Af=next(A for g,A in F if g==h);U=Af[a0]*Af[b0].T
   M=N[0]*x+N[1]*y+(b*x+c*y)*U
   temp=M.subs({x:2,y:3,b:5,c:7});cols=list(temp.rref()[1]);rows=list(temp[:,cols].T.rref()[1]);d0=sp.factor(M.extract(rows,cols).det())
   z=d0.subs({b:0,c:0});w=sp.diff(d0,b);g=sp.gcd(z,w)
   q=sp.factor(z);P=[]
   if len(cols)>=4:
    # Each nonzero rationally diagonal pencil must have rank at most r, and any maximal minor split.
    for i,k in it.product(it.combinations(range(6),len(rows)),it.combinations(range(6),len(cols))):
        A=M.extract(i,k);t=sp.factor(A.det(method='berkowitz'))
        if t==0:continue
        L=sp.factor(t.subs({b:0,c:0}));N0=sp.factor(sp.diff(t,b));f=sp.factor(sp.gcd(L,N0))
        P.append(dict(rows=i,cols=k,det=str(t),fixed_factor=str(f)))
   sv=sp.Matrix.hstack(N[0]+b*U,N[1]+c*U)
   t0=sp.Matrix.vstack(N[0]+b*U,N[1]+c*U)
   print('side',j,'mode',h,'normal rank',len(cols),'row spans',[sv.subs({b:k,c:l}).rank()for k,l in [(0,0),(0,1),(1,0),(1,1)]],'col spans',[t0.subs({b:k,c:l}).rank()for k,l in [(0,0),(0,1),(1,0),(1,1)]],'max det',d0,'common',g,flush=True)
   R.append(dict(side=j,axis=h,forms=[list(map(str,q))for q in Q],rank=len(cols),row=rows,col=cols,minors=P))
 with Path('FMM-A1497-protected-six-pencils-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
