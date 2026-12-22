"""Canonical block-diagonal kernel and admissible base signatures."""
from fmm_a1907_hook_line_quadratic_ranks import *
def shape(h):
 t=sp.symbols('t')
 e=sp.eye(4).columnspace()
 return [
   [[sp.Matrix([1,1,0,-1/t]),sp.Matrix([0,-t,1,0])], [sp.Matrix([1,1,0,0])], [sp.Matrix([0,0,1,-1])]],
   [[e[0],e[1]], [e[1]-e[2]], [e[3]]],
   [[sp.Matrix([0,1,-1/t,0]),sp.Matrix([0,0,-1,1])],[e[0]],[e[3]]],
   [[sp.Matrix([1,0,1,-t]),sp.Matrix([0,1,0,t])],[e[0]],[e[2]]],
   [[sp.Matrix([1,0,1,t]),e[1]],[e[0]-e[1]],[e[2]]],
   [[e[0],e[3]],[e[0]-e[1]],[e[2]]],
 ][h]
KS=[(0,0),(0,2),(1,1),(2,1),(3,0),(3,3)]
def main():
 t=sp.symbols('t');M=canonical();W=[U.col_join(sp.zeros(3,4))for U in M[0]]+[sp.zeros(3,4).col_join(V)for V in M[1]]
 D=json.load(open('FMM-A1907-hook-line-quadratic-ranks-result.json'));q=sp.symbols('a b c d')
 R=[]
 for k,((j,c,H),d) in enumerate(zip(iter_cases(),D)):
  for h,UV in enumerate(H):
   d0=d['cases'][h]
   if d0['generic_rank'] !=5:continue
   U=UV[0] if len(UV)==1 else UV[0]+t*UV[1]
   F,Q,S,P=hook(W,U,c)
   V=shape(KS.index((k,h)));B=sp.Matrix.hstack(*sum(V,[]))
   assert B.det()!=0
   X=B*sp.Matrix(q)
   qq=sp.Matrix([X[i]*X[j]for i in range(4)for j in range(i,4)])
   val=(F*qq).applyfunc(sp.factor)
   allowed=[q[i]*q[j]for i,j in [(0,2),(1,2),(0,3),(1,3),(2,3)]]
   M0=sp.Matrix([[sp.Poly(p,*q).coeff_monomial(z)for z in allowed]for p in val])
   assert (val-M0*sp.Matrix(allowed)).applyfunc(sp.factor)==sp.zeros(F.rows,1)
   assert M0.rank()==5
   CT=[]
   for Y in V:
    yy=q[:len(Y)]
    Z=mx(P,sp.Matrix.hstack(*Y)*sp.Matrix(yy));r=U.T*Z;s=Z*sp.Matrix(c)
    a=(U.T*s)[0]
    CT.append(dict(a=str(sp.factor(a)),row=list(map(str,r.applyfunc(sp.factor))),col=list(map(str,s.applyfunc(sp.factor)))))
   print(c,h,'det',sp.factor(B.det()),CT,flush=True)
   R.append(dict(c=c,line=h,det=str(sp.factor(B.det())),blocks=CT))
 with open('FMM-A1914-hook-rank-five-canonical-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
