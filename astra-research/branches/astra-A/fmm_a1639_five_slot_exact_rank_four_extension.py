"""Balanced order-3 defect one extension, including exact commuting diagonalizability."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp

def attempt(M,rr):
 n=3;d=next(M[i]for i in range(3)if M[i].det());G=d.inv()
 Ms=[a*G for a in M]
 # Use independent relative slices by choosing two whose commutator has rank 2.
 tup=next(((A,B)for A,B in it.combinations(Ms,2)if (A*B-B*A).rank()==2),None)
 if tup is None:return None
 A,B=tup;D=A*B-B*A
 Cl=sp.Matrix.hstack(*D.columnspace());R=Cl.gauss_jordan_solve(D)[0]
 l=D.T.nullspace()[0].T;r=D.nullspace()[0]
 x=sp.symbols('a b c d');a,b,c,d=x
 u=Cl*sp.Matrix([a,b]);v=Cl*sp.Matrix([c,d]);p=a*R[1,:]-b*R[0,:];q=c*R[1,:]-d*R[0,:]
 E=sp.linear_eq_to_matrix([*(l*(A*v-B*u)),*((p*B-q*A)*r)],list(x))[0]
 lin=sp.Matrix.hstack(*E.nullspace())
 J=[]
 for i in range(30):
    m0=lin*sp.Matrix([rr.randint(-2,2)for _ in range(lin.cols)])
    a,b,c,d=m0;delta=a*d-b*c
    if not delta:continue
    for s,k in zip(x,m0):
       pass
    sub=dict(zip(x,m0));uu=u.subs(sub);vv=v.subs(sub);pp=p.subs(sub)/delta;qq=q.subs(sub)/delta
    s0,s1=sp.symbols('p q')
    F0,V0=sp.linear_eq_to_matrix([*(A*vv-B*uu+uu*s1-vv*s0),*(pp*B-qq*A+s0*qq-s1*pp)],(s0,s1))
    try: sol=F0.gauss_jordan_solve(V0)
    except ValueError:continue
    assert not sol[1];s0,s1=sol[0]
    A1=A.row_join(uu).col_join(pp.row_join(sp.Matrix([[s0]])))
    B1=B.row_join(vv).col_join(qq.row_join(sp.Matrix([[s1]])))
    assert A1*B1==B1*A1
    for A2 in [A1+k*B1 for k in range(4)]:
       P=A2.charpoly().as_poly()
       if sp.gcd(P,P.diff()).degree()==0:
          return dict(variables=list(map(str,m0)),constraint_rank=E.rank(),A=[[str(v)for v in r]for r in A1.tolist()],B=[[str(v)for v in r]for r in B1.tolist()],squarefree=str(P.as_expr()))
    J.append(dict(vars=list(map(str,m0)),spectrum=str(A1.charpoly().as_expr())))
 return dict(constraint_rank=E.rank(),singular_extensions=J)
def main():
 rr=random.Random(6319152)
 D=json.loads(Path('FMM-A1638-five-slot-two-common-counterpilot.json').read_text());R=[]
 for g in D:
   terms=[(sp.Rational(t),[[sp.Rational(z)for z in v]for v in V])for t,V in g['terms']]
   T={(i,j,k):sum(t*A[i]*B[j]*C[k]for t,(A,B,C) in terms)for i,j,k in it.product(range(3),repeat=3)}
   M=[sp.Matrix(3,3,lambda j,k:T[i,j,k])for i in range(3)]
   # Pick an invertible linear combination followed by two independent slices.
   hit=None
   checks=[]
   for _ in range(5):
      W=sp.Matrix(3,3,lambda i,j:rr.randint(-2,2))
      if not W.det():continue
      A=[sum((x*m for x,m in zip(w,M)),sp.zeros(3))for w in W.tolist()]
      if not any(a.det()for a in A):continue
      hit=attempt(A,rr)
      if hit and hit.get('squarefree'):break
   R.append(dict(tau=g['tau'],lams=g['lams'],extension=hit))
   print(g['tau'],g['lams'],hit and hit.get('squarefree'),flush=True)
 with Path('FMM-A1639-five-slot-exact-rank-four-extension.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
