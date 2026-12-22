"""Exact contradiction for four secant terms via simultaneous rank-four cuts."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1823_affine_near_block_koszul_robustness import rr
def residual(F):
 C=[j for j in range(F.cols)if all(not F[i,j].free_symbols for i in range(F.rows))]
 D=[j for j in range(F.cols)if j not in C]
 P=sp.Matrix.hstack(*F[:,C].T.nullspace()).T
 return (P*F[:,D]).applyfunc(sp.expand),rr(F[:,C])
def schur2(F):
 for I in it.combinations(range(F.rows),2):
    for J in it.combinations(range(F.cols),2):
       M=F.extract(I,J)
       if any(z.free_symbols for z in M):continue
       d=M.det()
       if d:
          E=F-F[:,J]*M.inv()*F[I,:]
          return [[list(I),list(J),str(d)],[sp.expand(z)for z in E if z]]
def subtriple(X,Y):
 eq=[];h=[]
 for F in (X.row_join(Y),X.col_join(Y).T):
    R,b=residual(F)
    if b>4:return True,[sp.Integer(1)],[['constant rank',b]]
    k=4-b
    if not k:eq+=[sp.expand(z)for z in R if z];h.append(['constant rank',b]);continue
    for I in it.combinations(range(R.rows),k):
       stop=False
       for J in it.combinations(range(R.cols),k):
          Z=R.extract(I,J)
          if any(u.free_symbols for u in Z):continue
          d=Z.det()
          if d:
             P=R-R[:,J]*Z.inv()*R[I,:]
             eq.extend(sp.expand(z)for z in P if z)
             h.append([b,list(I),list(J),str(d)]);stop=True
             break
       if stop:break
    else:return None,eq,h
 return True,eq,h
def main():
 R=[]
 for S in json.loads(Path('FMM-A1849-secant-four-completion-obstruction-result.json').read_text()):
    A,B=[sp.Matrix(M).applyfunc(sp.Rational)for M in S['matrices']];a,b=S['sizes']
    hold=set(it.product(range(a),range(a)))|set(it.product(range(a,a+b),range(a,a+b)))
    X,Y=A.copy(),B.copy()
    for i,j in hold:X[i,j]=sp.Symbol('x%d_%d'%(i,j));Y[i,j]=sp.Symbol('y%d_%d'%(i,j))
    U,n=residual(X.row_join(Y));v=schur2(U)
    print(S['E'],'first pivot',None if not v else v[0],flush=True)
    if v:
       z,e=v;e=[sp.expand(x)for x in e]
       G=sp.groebner(e,*sorted(X.free_symbols|Y.free_symbols,key=str));print('first reductions',[str(x)for x in G],flush=True)
       T0,T1=[T.applyfunc(lambda q:G.reduce(q)[1])for T in (X,Y)]
       good,E,H=subtriple(T0,T1)
       if good:
          D=sp.groebner([*e,*E],*sorted(X.free_symbols|Y.free_symbols,key=str));O=list(map(str,D))
          print('both ideal',O[:24],flush=True)
       else:O=[];print('no second pivot',flush=True)
       R.append(dict(E=S['E'],first_pivot=z,first_eq=list(map(str,e)),first_grobner=list(map(str,G)),second_pivot=H,second_eq=list(map(str,E)),joint=O))
    else:R.append(dict(E=S['E'],missing=True))
 with Path('FMM-A1850-secant-four-two-cuts-exact-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
