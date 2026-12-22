"""Find a rank-matched tight contraction on every shortened host."""
from fmm_a1881_native_slice_annihilator_screen import *
from fractions import Fraction
def rrmod(R,p=101):
 A=[[int(sp.Rational(v).p)*pow(int(sp.Rational(v).q),-1,p)%p for v in x]for x in R]
 if not A:return 0
 r=0;n=len(A[0])
 for j in range(n):
  piv=next((i for i in range(r,len(A))if A[i][j]),None)
  if piv is None:continue
  A[r],A[piv]=A[piv],A[r]
  u=pow(A[r][j],-1,p);A[r]=[x*u%p for x in A[r]]
  for i in range(r+1,len(A)):
   if A[i][j]:
    a=A[i][j];A[i]=[(x-a*y)%p for x,y in zip(A[i],A[r])]
  r+=1
  if r==len(A):return r
 return r
def shifts(n):
 ray=[v for v in it.product([0,1,-1],repeat=n)if next((a for a in v if a),0)==1]
 # Build annihilating dual subspaces directly, because checking quotient T
 # is then a tensor contraction with exact integer short coordinates.
 for d in [1,2]:
  Seen=set()
  for R in it.combinations(ray,d):
   A=sp.Matrix(R);B=A.rref()[0]
   if B.rank()!=d:continue
   key=tuple(B)
   if key not in Seen:
    Seen.add(key); yield B
def main():
 S,*_=frame();R=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100 or tuple(sorted(d))not in [(3,6,8),(4,5,8)]:continue
  old=[len(span(S[i][h]for i in g))for h in range(3)];F=make(S,g,w,t['c']);A=[old.index(k)for k in (8,6,4)]
  L=prep(F,A);X=[l[0]for l in L]
  Z=[V0.col_join(sp.zeros(X[1][0].rows,V0.cols))for V0 in X[0]]+[sp.zeros(X[0][0].rows,V0.cols).col_join(V0)for V0 in X[1]]
  n=Z[0].cols;best=100;allB=[]
  for B in shifts(n):
   if B.rows!=2:continue
   Q=[M*B.T for M in Z];w0=rrmod([list(M)for M in Q]);b0=rrmod(sp.Matrix.hstack(*Q).T.tolist())
   if 1+w0-b0>best:continue
   m=sp.Matrix.hstack(*[sp.Matrix(list(V))for V in Q]).rank();rB=sp.Matrix.hstack(*Q).rank()
   g0=1+m-rB
   if g0<best:allB=[]
   if g0<=best:
    best=g0;allB.append(dict(dual=[[str(t)for t in r]for r in B.tolist()],aslices=m,killed=8-m,Bwidth=rB,cap=1+m))
  R.append(dict(target=J,core=k,shape=[8,Z[0].rows,n],min_gap=best,examples=allB[:12],multiplicity=len(allB)))
  print(J,'shape',d,'gap',best,'examples',allB[:2],flush=True)
 with open('FMM-A1949-tight-short-projections-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
