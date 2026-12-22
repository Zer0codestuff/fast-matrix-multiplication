"""Singular n-by-n slice space, rank n+1: all left/right kernel cross pairings vanish."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1684_finite_planes_order8_exact_transport import make
def main():
 D=json.loads(Path('FMM-A1683-native-surviving-plane-simple-upper.json').read_text())
 rr=random.Random(63154380);R=[]
 for d in D:
   h,k=d['h'],d['i'];source=d['sources']
   if not all(s[0]=='chars'for s in source):continue
   n=[d['dims'][(h+j)%3]for j in (1,2)]
   if n!=[8,8]:continue
   A,J=make(h,k);M=[sp.Matrix([[sp.Rational(str(x))for x in r]for r in a.tolist()])for a in A]
   P=sp.Matrix.hstack(*sp.Matrix.hstack(*M).columnspace())
   Q=sp.Matrix.hstack(*(r.T for r in sp.Matrix.vstack(*M).rowspace()))
   if P.cols!=8 or Q.cols!=8:
      print(h,k,source,"effective",P.cols,Q.cols,flush=True);continue
   M=[Q.gauss_jordan_solve(P.gauss_jordan_solve(A)[0].T)[0].T for A in M]
   def at(v):return sum((a*m for a,m in zip(v,M)),sp.zeros(8))
   R0=[]
   for t in range(80):
      v=[rr.randint(-2,2)for _ in range(6)];X=at(v)
      if X.rank()!=7:continue
      R0.append((v,X.T.nullspace()[0].T,X.nullspace()[0]))
      if len(R0)==8:break
   hit=None
   for (u,l,_),(v,_,r)in it.product(R0,repeat=2):
      z=[(l*A*r)[0,0]for A in M]
      if any(z):hit=dict(u=u,v=v,value=list(map(str,z)));break
   print(h,k,source,'cross',hit,flush=True)
   R.append(dict(h=h,k=k,source=source,hit=hit))
 with Path('FMM-A1686-singular-corank-one-cross-kernel-obstruction.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
