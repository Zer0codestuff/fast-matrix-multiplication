"""Handle the four nongeneric rank-five hook endpoints without closure assumptions."""
from fmm_a1918_hook_rank_five_all_certified import *
def main():
 M=canonical();W=[U.col_join(sp.zeros(3,4))for U in M[0]]+[sp.zeros(3,4).col_join(V)for V in M[1]]
 D=json.load(open('FMM-A1918-hook-rank-five-all-certified-result.json'));q=sp.symbols('p q x y')
 R=[]
 for e in D:
  for d in e['exceptions']:
   if d['out']['state']!='open-structure':continue
   C=e['c'];UV=next(H for j,c,H in iter_cases()if c==tuple(C))[e['line']];U=UV[0]
   F,Q,S,P=hook(W,U,C);AR=annih(S)
   E=sp.eye(4).columnspace()
   if C==[0,0,0,1]:P2=[E[2],E[3]];X=E[0]+E[1];Y=E[0]
   if C==[0,0,1,0]:P2=[E[2],E[3]];X=E[0];Y=E[1]
   if C==[0,1,0,1]:P2=[E[0],E[1]];X=E[2]-E[3];Y=E[2]-X
   if C==[1,0,-1,0]:P2=[E[0],E[1]];X=E[2];Y=E[3]+X
   B=sp.Matrix.hstack(*P2,X,Y);assert B.det()
   s=sp.Matrix(C);r=U.T; p=[mx(P,z)for z in P2];x=mx(P,X);y=mx(P,Y)
   assert r*x*s==sp.zeros(1,1) and x*s==sp.zeros(6,1)and all(r*z==sp.zeros(1,4)for z in p)
   assert (r*y*s)[0]
   phi=eval_quad(F,B*sp.Matrix(q)).applyfunc(sp.factor)
   py=sp.Matrix([[sp.Poly(a,*q).coeff_monomial(z)for z in [q[0]*q[3],q[1]*q[3]]]for a in phi])
   assert py.rank()==1
   py0=next(py[:,j]for j in range(2)if any(py[:,j]))
   inn=[q[0]*q[2],q[1]*q[2],q[3]*q[3],q[2]*q[3]]
   I=sp.Matrix([[sp.Poly(a,*q).coeff_monomial(z)for z in inn]for a in phi])
   assert I.row_join(py0).rank()==5
   assert (phi-I*sp.Matrix(inn)-py*sp.Matrix([q[0]*q[3],q[1]*q[3]])).applyfunc(sp.factor)==sp.zeros(AR.rows,1)
   VP=sp.Matrix.hstack(*[AR*sp.Matrix(list((z*s)*v.T))for z in p for v in s.T.nullspace()])
   Nh=annih(VP.row_join(py));N0=annih(VP)
   A=N0*py
   assert A.rank() in (0,1)
   ell=next(py[i,:]for i in range(py.rows)if any(py[i,:]))
   if A.rank()==1:
    assert (annih(py.T)*A.T).applyfunc(sp.factor)==sp.zeros(1,A.rows)
   else:
    assert VP.rank()==6
    idx=next(j for j in range(2)if any(py[:,j]))
    v,_=VP.gauss_jordan_solve(py[:,idx]);D0=sp.Matrix(2,3,list(v))
    al=next(i for i in range(py.rows)if any(py[i,:]));ell=py[al,:]
    assert D0.rank()==2
    assert (VP*v-py[:,idx]).applyfunc(sp.factor)==sp.zeros(AR.rows,1)

   C0=Nh*phi
   # To force a y≠0 signature out of the requisite residual span, test y².
   # Outside y=0, set y=1; report a direct span inconsistency or the equations.
   CZ=C0.subs(q[3],1).applyfunc(sp.factor)
   R0=sp.groebner(CZ,*q[:3]);assert list(R0)==[1]
   print(C,'rank-f-supp',VP.rank(),A.rank(),'G',list(R0),'quot forms',[str(z)for z in CZ if z],flush=True)
   R.append(dict(c=C,groebner=list(map(str,R0)),forms=[str(z)for z in CZ if z]))
 with open('FMM-A1920-hook-rank-five-singular-verified-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
